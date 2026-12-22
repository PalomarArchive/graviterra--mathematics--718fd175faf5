module

public import TetraStereo.Engine.RingRotorSplitExtremaLast
public import TetraStereo.Engine.RingRotorSplitExtremaObserved

@[expose] public section

/-!
# The information in the full record curve
The terminal orientation and the tail counts generate exactly the σ-field of
the curve. No information on physical arrival times is used in either direction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace TetraStereo.Engine.RingSaddle.Extrema
variable {Ω : Type*} {c d : ℝ} {F : Ω → ℝ → ℝ}

/-- Information from the final bit and the count in each terminal interval. -/
@[instance_reducible] def markedCounts (F : Ω → ℝ → ℝ) (d : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => mark (F ω) d) inferInstance ⊔
    ⨆ x : Ioc 0 d, MeasurableSpace.comap (fun ω => (turns (F ω) x.val d).ncard) inferInstance

theorem markedCounts_le {m : MeasurableSpace Ω} :
    markedCounts F d ≤ m ↔ Measurable[m] (fun ω => mark (F ω) d) ∧
    ∀ x ∈ Ioc 0 d, Measurable[m] fun ω => (turns (F ω) x d).ncard := by
  unfold markedCounts
  rw [sup_le_iff,iSup_le_iff,← measurable_iff_comap_le]
  exact and_congr_right fun _ => ⟨fun h x hx => measurable_iff_comap_le.mpr (h ⟨x,hx⟩),
    fun h i => measurable_iff_comap_le.mp (h i i.property)⟩

section
variable [MeasurableSpace Ω]

private theorem samples_meas (r : ℕ → ℝ) (n : ℕ)
    (hm : ∀ i ≤ n, Measurable fun ω => mark (F ω) (r i)) :
    Measurable fun ω => ∑ i ∈ Finset.range n,
      if mark (F ω) (r i) = mark (F ω) (r (i+1)) then (0 : ℕ) else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun i hi => hm i (by omega)).add (Measurable.ite
      (measurableSet_eq_fun (hm n (by omega)) (hm _ le_rfl))
      measurable_const measurable_const)

theorem count_of_mark (h : ∀ ω, Path (F ω)) (hc : 0 < c) (hcd : c ≤ d)
    (hm : ∀ x ∈ Ioc 0 d, Measurable fun ω => mark (F ω) x) :
    Measurable fun ω => (turns (F ω) c d).ncard := by
  rcases hcd.eq_or_lt with rfl|hcd
  · simp [turns]
  let s (n : ℕ) := (d-c)/(n.succ : ℝ)
  let r (n i : ℕ) := c + (i:ℝ) * s n
  have hs (n : ℕ) : 0 < s n := div_pos (sub_pos.mpr hcd) (by positivity)
  have hstart (n : ℕ) : r n 0 = c := by simp [r]
  have hend (n : ℕ) : r n (n+1) = d := by
    change c + (n.succ : ℝ) * ((d-c)/n.succ) = d
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  have hstep (n i : ℕ) : r n (i+1) - r n i = s n := by simp [r]; ring
  have hinc (n : ℕ) : StrictMono (r n) := strictMono_nat_of_lt_succ fun i =>
    sub_pos.mp ((hstep n i).symm ▸ hs n)
  apply measurable_of_tendsto_metrizable (f := fun n ω => ∑ i ∈ Finset.range (n+1),
    if mark (F ω) (r n i) = mark (F ω) (r n (i+1)) then (0:ℕ) else 1)
  · intro n
    apply samples_meas
    intro i hi
    exact hm _ ⟨(hc.trans_eq (hstart n).symm).trans_le
      ((hinc n).monotone (Nat.zero_le _)),((hinc n).monotone hi).trans_eq (hend n)⟩
  rw [tendsto_pi_nhds]
  intro ω
  obtain ⟨ε,hε,hh⟩ := (h ω).mesh_count hc hcd.le
  have ht : Tendsto s atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (d-c)).comp (tendsto_add_atTop_nat 1)
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  exact (hh _ (r n) (hstart n) (hend n) (fun i _ => hinc n (Nat.lt_succ_self i))
    (fun i _ => (hstep n i).trans_lt hn)).symm

theorem mark_of_count (h : ∀ ω, Path (F ω)) (hc : 0 < c) (hcd : c ≤ d)
    (hd : Measurable fun ω => mark (F ω) d)
    (hn : Measurable fun ω => (turns (F ω) c d).ncard) :
    Measurable fun ω => mark (F ω) c := by
  have he : (fun ω => mark (F ω) c) =
      fun ω => ((2 * mark (F ω) d - 1) / (-1 : ℝ) ^ (turns (F ω) c d).ncard + 1)/2 := by
    ext ω
    rw [(h ω).parity hc hcd, mul_div_cancel_left₀ _ (by positivity)]
    ring
  rw [he]
  have hp : Measurable fun ω => (-1 : ℝ) ^ (turns (F ω) c d).ncard :=
    (measurable_of_countable (f := fun n : ℕ => (-1 : ℝ)^n)).comp hn
  exact ((((measurable_const.mul hd).sub measurable_const).div hp).add
    measurable_const).div measurable_const

end

theorem field_eq (h : ∀ ω, Path (F ω)) (h0 : ∀ ω, F ω 0 = 0) (hd : 0 < d) :
    observed (fun x ω => high (F ω) x) d = markedCounts F d := by
  rw [← observed_eq h h0]
  apply le_antisymm
  · let := markedCounts F d
    have hm := markedCounts_le.mp (le_refl (markedCounts F d))
    exact observed_le.mpr fun x hx => mark_of_count h hx.1 hx.2 hm.1 (hm.2 x hx)
  · let := observed (fun x ω => mark (F ω) x) d
    have hm := observed_le.mp (le_refl (observed (fun x ω => mark (F ω) x) d))
    exact markedCounts_le.mpr ⟨hm _ ⟨hd,le_rfl⟩,fun x hx => count_of_mark h hx.1 hx.2 hm⟩

assert_kernel_only field_eq
end TetraStereo.Engine.RingSaddle.Extrema
end
