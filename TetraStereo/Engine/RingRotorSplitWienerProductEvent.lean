module

public import TetraStereo.Engine.RingRotorSplitWienerProductSelect
public import TetraStereo.Engine.RingRotorSplitExtremaCylinderLater

@[expose] public section

/-!
# The full earlier-extremum identity from deterministic-level cylinders

Move each deterministic test to the full observation field first. Then
choose a grid point below the last switch, and use bounded convergence.
No independence of a random turn level and the driving path is needed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

variable {s q : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Process.exp_seen (P : Process μ ℱ B) (q s : ℝ) :
    Measurable[P.history q] (fun ω => exp (-(s * time B q ω))) := by
  have ht : Measurable[P.history q] (time B q) :=
    fun _ ha => ⟨P.time_meas q ha,(P.range_stop q).seen.known (P.range_stop q) ha⟩
  exact (show Measurable (fun t : ℝ => exp (-(s*t))) by fun_prop).comp ht

theorem Process.clock_seen (P : Process μ ℱ B) (hq : 0 < q) (hs : 0 < s) :
    Measurable[P.history q] (fun ω => lap (rates q (ranges B q) ω) s) :=
  (lap_rates_meas q hs).comp (P.restart hq).meas

theorem Process.exp_bound (P : Process μ ℱ B) (q : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂μ, ‖exp (-(s*time B q ω))‖ ≤ 1 := by
  filter_upwards [P.path] with ω hp
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs.le (hp.hit_nonneg _))

omit [IsProbabilityMeasure μ] in
theorem clock_bound (B : ℝ → Ω → ℝ) (q : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂μ, ‖lap (rates q (ranges B q) ω) s‖ ≤ 1 := by
  filter_upwards with ω
  have ht := lap_range (modes_pos (prepend q (ranges B q ω))) hs
  exact (Real.norm_of_nonneg ht.1.le).trans_le ht.2

theorem Process.event_at_level (P : Process μ ℱ B) (hq : 0 < q) (hqC : q ≤ C)
    (hs : 0 < s) (h : CylinderLaw μ B q (fun ω => exp (-(s*time B q ω)))
      (fun ω => lap (rates q (ranges B q) ω) s)) :
    ∀ A, MeasurableSet[switchData B C] A →
      (∫ ω in A, exp (-(s*time B q ω)) ∂μ) =
        ∫ ω in A, lap (rates q (ranges B q) ω) s ∂μ := by
  have hx := P.exp_seen q s
  have hy := P.clock_seen hq hs
  have ix := Integrable.of_bound (hx.mono (P.history_sub q) le_rfl).aestronglyMeasurable
    1 (P.exp_bound q hs)
  have iy := Integrable.of_bound (μ := μ) (hy.mono (P.history_sub q) le_rfl).aestronglyMeasurable
    1 (clock_bound B q hs)
  exact P.of_cylinders (hq.trans_le hqC) ix iy (P.cylinders_later hq hqC ix iy hx hy h)

theorem Process.early_event (P : Process μ ℱ B) (hc : 0 < C)
    (h : ∀ q ∈ Ioo 0 C, ∀ s : ℝ, 0 < s → CylinderLaw μ B q
      (fun ω => exp (-(s*time B q ω))) (fun ω => lap (rates q (ranges B q) ω) s)) :
    EventLaw μ B C (earlier B C) 0 := by
  intro s hs A ha
  let X := fun n j ω => exp (-(s*time B (priorGrid C n j) ω))
  let Y := fun n j ω => lap (rates (priorGrid C n j) (ranges B (priorGrid C n j)) ω) s
  have hx (n j : ℕ) : Measurable (X n j) :=
    (P.exp_seen _ _).mono (P.history_sub _) le_rfl
  have hy (n j : ℕ) : Measurable (Y n j) :=
    (P.clock_seen (priorGrid_mem hc n j).1 hs).mono (P.history_sub _) le_rfl
  refine select_limit (P.data_restart hc).sub ha (P.turnCell_seen hc) hx hy
    (fun n j => P.exp_bound (priorGrid C n j) hs)
    (fun n j => clock_bound B (priorGrid C n j) hs) ?_ ?_ (P.prior_lap hc hs)
  · intro n j
    have hm := priorGrid_mem hc n j
    exact P.event_at_level hm.1 hm.2.le hs (h _ hm s hs)
  · filter_upwards [P.prior_time hc] with ω hw
    exact ((hw.const_mul s).neg).rexp

assert_kernel_only Process.event_at_level
assert_kernel_only Process.early_event
end TetraStereo.Engine.RingSaddle.Wiener
