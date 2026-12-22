module

public import TetraStereo.Engine.RingRotorSplitSwitchBinomial

@[expose] public section

/-!
# Exact conditional count of changes on a fixed grid
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Switch
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {H : ℝ → MeasurableSpace Ω} {Y : ℝ → Ω → ℝ} {c d : ℝ} {E : Set Ω}

structure Chain (μ : Measure Ω) (H : ℝ → MeasurableSpace Ω) (Y : ℝ → Ω → ℝ) : Prop where
  sub : ∀ x > 0, H x ≤ m
  mono : ∀ x y : ℝ, 0 < x → x ≤ y → H x ≤ H y
  seen : ∀ x > 0, Measurable[H x] (Y x)
  parity : ∀ x y : ℝ, 0 < x → x ≤ y → ∀ E, MeasurableSet[H x] E →
    μ.real (E ∩ change Y x y) = μ.real E * flip x y

def sampled (Y : ℝ → Ω → ℝ) (r : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, if Y (r i) ω = Y (r (i+1)) ω then (0:ℕ) else 1

variable {r : ℕ → ℝ}

theorem Chain.sampled_meas (h : Chain μ H Y) (hr : Monotone r) (h0 : 0 < r 0)
    (n : ℕ) : Measurable[H (r n)] (sampled Y r n) := by
  induction n with
  | zero => unfold sampled; simp
  | succ n ih =>
    have ht := h0.trans_le (hr (Nat.zero_le n))
    have hn := hr (Nat.le_succ n)
    have hm := h.mono _ _ ht hn
    have he := measurableSet_eq_fun (m := H (r (n+1)))
      ((h.seen _ ht).mono hm le_rfl) (h.seen _ (ht.trans_le hn))
    unfold sampled
    simp only [Finset.sum_range_succ]
    exact (ih.mono hm le_rfl).add (Measurable.ite he measurable_const measurable_const)

variable [IsFiniteMeasure μ]

theorem Chain.same (h : Chain μ H Y) (hc : 0 < c) (hd : c ≤ d)
    (hm : MeasurableSet[H c] E) :
    μ.real (E ∩ (change Y c d)ᶜ) = μ.real E * (1-flip c d) := by
  have hv : MeasurableSet (change Y c d) :=
    (measurableSet_eq_fun ((h.seen _ hc).mono (h.sub _ hc) le_rfl)
      ((h.seen _ (hc.trans_le hd)).mono (h.sub _ (hc.trans_le hd)) le_rfl)).compl
  have hu : (E ∩ (change Y c d)ᶜ) ∪ (E ∩ change Y c d) = E := by
    rw [← inter_union_distrib_left,compl_union_self,inter_univ]
  have hj : Disjoint (E ∩ (change Y c d)ᶜ) (E ∩ change Y c d) :=
    Set.disjoint_left.mpr fun _ hw hx => hw.2 hx.2
  have hh := measureReal_union (μ := μ) hj ((h.sub _ hc _ hm).inter hv)
  rw [hu,h.parity _ _ hc hd _ hm] at hh
  linarith

theorem Chain.histogram (h : Chain μ H Y) (hr : Monotone r) (h0 : 0 < r 0)
    (hE : MeasurableSet[H (r 0)] E) {p : ℝ} (hp : p < 1)
    (he : ∀ i, flip (r i) (r (i+1)) = p) (n k : ℕ) :
    μ.real (E ∩ {ω | sampled Y r n ω = k}) = μ.real E * bin p n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [sampled,bin]
  | succ n ih =>
    let A := fun k => E ∩ {ω | sampled Y r n ω = k}
    let B := change Y (r n) (r (n+1))
    have ht := h0.trans_le (hr (Nat.zero_le n))
    have hn := hr (Nat.le_succ n)
    have hm (k : ℕ) : MeasurableSet[H (r n)] (A k) :=
      (h.mono _ _ h0 (hr (Nat.zero_le n)) _ hE).inter
        ((h.sampled_meas hr h0 n) (measurableSet_singleton k))
    have hv : MeasurableSet B :=
      (measurableSet_eq_fun ((h.seen _ ht).mono (h.sub _ ht) le_rfl)
        ((h.seen _ (ht.trans_le hn)).mono (h.sub _ (ht.trans_le hn)) le_rfl)).compl
    have hs (k : ℕ) : μ.real (A k ∩ Bᶜ) = μ.real E * bin p n k * (1-p) := by
      rw [h.same ht hn (hm k),he,← ih]
    cases k with
    | zero =>
      have hu : E ∩ {ω | sampled Y r (n+1) ω = 0} = A 0 ∩ Bᶜ := by
        ext ω
        by_cases hx : Y (r n) ω = Y (r (n+1)) ω <;>
          simp [A,B,change,sampled,Finset.sum_range_succ,hx]
      rw [hu,hs]
      simp [bin,pow_succ,mul_assoc]
    | succ k =>
      have hu : E ∩ {ω | sampled Y r (n+1) ω = k+1} = (A k ∩ B) ∪ (A (k+1) ∩ Bᶜ) := by
        ext ω
        by_cases hx : Y (r n) ω = Y (r (n+1)) ω <;>
          simp [A,B,change,sampled,Finset.sum_range_succ,hx]
      have hj : Disjoint (A k ∩ B) (A (k+1) ∩ Bᶜ) :=
        Set.disjoint_left.mpr fun _ hw hx => hx.2 hw.2
      rw [hu,measureReal_union hj ((h.sub _ ht _ (hm _)).inter hv.compl),hs,
        h.parity _ _ ht hn _ (hm k),he,bin_step hp]
      unfold A
      rw [ih k]
      ring

assert_kernel_only Chain.histogram
end TetraStereo.Engine.RingSaddle.Switch
