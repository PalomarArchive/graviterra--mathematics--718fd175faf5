module

public import TetraStereo.Engine.RingRotorSplitWienerProductBrownian
public import TetraStereo.Engine.RingRotorSplitPoissonMeshRatio

@[expose] public section

/-!
# Removing a lower cutoff in the product over turns

All cutoffs are deterministic and positive and need only converge to zero.
No monotonicity and no exclusion of turns at a cutoff are required.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

theorem cutoff_product {f : ℝ → ℝ} {r : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (hp : Extrema.Path f) (hv : Turns.Valid C r) (he : range r = Extrema.turns f 0 C)
    (hr : Summable (fun i => r i ^ 2)) {c : ℕ → ℝ} (hn : ∀ n, c n ∈ Ioo 0 C)
    (ht : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => ∏ᶠ a ∈ Extrema.turns f (c n) C, GridWeight.factor (√(2*s)) a)
      atTop (𝓝 (∏' i, rangeFactor (√(2*s)) (r i))) := by
  have hf (n : ℕ) := hp.turns_finite (hn n).1 (hn n).2.le
  have hi (n : ℕ) : (r ⁻¹' Extrema.turns f (c n) C).Finite :=
    (hf n).preimage hv.ordered.injective.injOn
  let U (n : ℕ) := (hi n).toFinset
  have hu (n i : ℕ) : i ∈ U n ↔ r i ∈ Extrema.turns f (c n) C :=
    (hi n).mem_toFinset
  have hlim : Tendsto U atTop atTop := by
    refine tendsto_atTop.2 fun I => ?_
    change ∀ᶠ n in atTop, ∀ i ∈ I, i ∈ U n
    rw [eventually_all_finset]
    intro i _
    have hb : r i ∈ Extrema.turns f 0 C := he ▸ mem_range_self _
    filter_upwards [ht.eventually (gt_mem_nhds (hv.positive i))] with n h
    exact (hu n i).mpr ⟨⟨h.le,hb.1.2⟩,hb.2⟩
  apply ((lap_hasProd hr hs).multipliable.hasProd.comp hlim).congr
  intro n
  rw [finprod_mem_eq_finite_toFinset_prod _ (hf n)]
  refine Finset.prod_bij (fun i _ => r i)
    (fun i hi => (hf n).mem_toFinset.mpr ((hu n i).mp hi))
    (fun _ _ _ _ heq => hv.ordered.injective heq) ?_ ?_
  · intro b hb
    have hb' := (hf n).mem_toFinset.mp hb
    have hb0 : b ∈ range r := he.symm ▸
      (show b ∈ Extrema.turns f 0 C from ⟨⟨hb'.2.1.le,hb'.1.2⟩,hb'.2⟩)
    obtain ⟨i,rfl⟩ := hb0
    exact ⟨i,(hu n i).mpr hb',rfl⟩
  · intro i _
    exact rangeFactor_of_pos (by positivity) (hv.positive i)

theorem cutoff_factor {s : ℝ} (hs : 0 < s) {c : ℕ → ℝ} (hn : ∀ n, c n ∈ Ioo 0 C)
    (ht : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => GridWeight.factor (√(2*s)) (c n)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => 1 - s*(c n)^2/3) atTop (𝓝 1) := by
    simpa using (((ht.pow 2).const_mul s).div_const 3).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    change _ ≤ √(2*s)*c n / sinh (√(2*s)*c n)
    rw [← rangeFactor_of_pos (by positivity) (hn n).1]
    linarith [rangeFactor_error hs (c n)]
  · exact fun n => GridWeight.factor_le (by positivity) (hn n).1

theorem Process.lap_cutoff (P : Process μ ℱ B) (hc : 0 < C) {s : ℝ} (hs : 0 < s)
    {c : ℕ → ℝ} (hn : ∀ n, c n ∈ Ioo 0 C) (ht : Tendsto c atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (∏ᶠ r ∈ Extrema.turns (track B ω) (c n) C, GridWeight.factor (√(2*s)) r) *
      (GridWeight.factor (√(2*s)) C / GridWeight.factor (√(2*s)) (c n)) *
      (2/(1+cosh (√(2*s)*c n)))) atTop (𝓝 (lap (rates C (ranges B C) ω) s)) := by
  filter_upwards [P.path,(P.restart hc).valid hc,P.enumeration hc,P.summable_turns hc]
    with ω hp hv he hr
  have ht' : Tendsto (fun n => 2/(1+cosh (√(2*s)*c n))) atTop (𝓝 1) := by
    have ha := (continuous_cosh.tendsto _).comp (ht.const_mul (√(2*s)))
    simpa only [Function.comp_def,mul_zero,cosh_zero,show (2:ℝ)/(1+1) = 1 by norm_num] using! (tendsto_const_nhds (x := (2:ℝ))).div
      (ha.const_add 1) (by positivity)
  have hf := cutoff_product hs hp hv he hr hn ht
  have hg := (tendsto_const_nhds (x := GridWeight.factor (√(2*s)) C)).div
    (cutoff_factor hs hn ht) one_ne_zero
  rw [lap_rates hr hs C,rangeFactor_of_pos (by positivity) hc,mul_comm (√(2*s)*C/sinh (√(2*s)*C))]
  simpa only [div_one,mul_one,GridWeight.factor] using! (hf.mul hg).mul ht'

assert_kernel_only Process.lap_cutoff
end TetraStereo.Engine.RingSaddle.Wiener
