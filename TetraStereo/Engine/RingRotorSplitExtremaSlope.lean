module

public import TetraStereo.Engine.RingRotorSplitExtrema
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Which side gains range?
At every positive range the _opposite_ extreme has already been reached strictly
earlier. Thus the high-water mark is affine immediately to the left, even if the
clock has a plateau to the right. A one-sided fundamental theorem gives the full
integral identity with the first-attainment convention.
-/

noncomputable section
open Set Filter Topology MeasureTheory

namespace TetraStereo.Engine.RingSaddle.Extrema

variable {f : ℝ → ℝ} {c d : ℝ}

namespace Path

theorem high_lip (h : Path f) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |high f c - high f d| ≤ |c - d| := by
  rcases le_total c d with hcd|hdc
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.high_mono hcd)), abs_of_nonpos (sub_nonpos.mpr hcd)]
    linarith [h.range_eq hc,h.range_eq hd,h.low_anti hcd]
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.high_mono hdc)), abs_of_nonneg (sub_nonneg.mpr hdc)]
    linarith [h.range_eq hc,h.range_eq hd,h.low_anti hdc]

theorem high_cont (h : Path f) (hc : 0 < c) : ContinuousAt (high f) c := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min c ε,lt_min hc hε,fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  exact (h.high_lip (by linarith [(abs_lt.mp (lt_min_iff.mp hx).1).1] : 0 ≤ x)
    hc.le).trans_lt (lt_min_iff.mp hx).2

theorem mark_measurable (h : Path f) : Measurable (mark f) := by
  have hs := measurableSet_eq_fun (h.cont.measurable.comp h.hit_mono.measurable)
    h.high_mono.measurable
  exact Measurable.ite hs measurable_const measurable_const

theorem mark_bound (f : ℝ → ℝ) (x : ℝ) : ‖mark f x‖ ≤ 1 := by
  rcases mark_cases f x with e|e <;> simp [e]

private theorem mark_expr (h : Path f) (hc : 0 < c) :
    (f (hit f c) - high f c) / c + 1 = mark f c := by
  rw [h.endpoint hc, ← eq_sub_iff_add_eq, div_eq_iff hc.ne']
  ring

private theorem mark_limit (h : Path f) (hc : 0 < c) {l : Filter ℝ} (hl : l ≤ 𝓝 c)
    {y : ℝ} (hy : Tendsto (hit f) l (𝓝 y)) :
    Tendsto (mark f) l (𝓝 ((f y - high f c) / c + 1)) := by
  have hs : Tendsto (fun z => f (hit f z)) l (𝓝 (f y)) := (h.cont.tendsto y).comp hy
  have hz : Tendsto (fun z => z) l (𝓝 c) := tendsto_id.mono_left hl
  have ht := (((hs.sub ((h.high_cont hc).tendsto.mono_left hl)).div hz hc.ne').add_const 1)
  exact ht.congr' (Filter.Eventually.mono (hl (lt_mem_nhds hc)) fun _ hpos =>
    h.mark_expr hpos)

theorem mark_left (h : Path f) (hc : 0 < c) :
    Tendsto (mark f) (𝓝[<] c) (𝓝 (mark f c)) := by
  have hlim := h.mark_limit hc nhdsWithin_le_nhds (h.hit_left hc)
  rwa [h.mark_expr hc] at hlim

theorem mark_right (h : Path f) (hc : 0 < c) :
    ∃ y, Tendsto (mark f) (𝓝[>] c) (𝓝 y) :=
  ⟨_,h.mark_limit hc nhdsWithin_le_nhds (h.hit_mono.tendsto_nhdsGT c)⟩

/-- At a fresh upper record the lower extreme was already in place. -/
theorem low_old (h : Path f) (hc : 0 < c) (hm : mark f c = 1) :
    ∃ t ∈ Ico 0 (hit f c), f t = low f c := by
  obtain ⟨t,ht,he⟩ := h.low_attained c
  refine ⟨t,⟨ht.1,lt_of_le_of_ne ht.2 ?_⟩,he⟩
  intro ht'
  rw [ht'] at he
  have hx := h.endpoint hc
  rw [hm] at hx
  linarith [h.range_eq hc.le]

theorem low_flat (h : Path f) (hc : 0 < c) (hm : mark f c = 1) :
    ∀ᶠ z in 𝓝[<] c, low f z = low f c := by
  obtain ⟨t,ht,he⟩ := h.low_old hc hm
  filter_upwards [(h.hit_left hc).eventually (lt_mem_nhds ht.2), self_mem_nhdsWithin]
    with z hz hzc
  exact le_antisymm ((h.low_le ⟨ht.1,le_of_lt hz⟩).trans_eq he) (h.low_anti (le_of_lt hzc))

theorem left_affine (h : Path f) (hc : 0 < c) :
    ∀ᶠ z in 𝓝[<] c, high f z = high f c + mark f c * (z - c) := by
  rcases mark_cases f c with hm|hm
  · have ha : mark (-f) c = 1 := by rw [h.mark_neg hc,hm,sub_zero]
    filter_upwards [h.neg.low_flat hc ha] with z hz
    simpa [low,hm] using hz
  · filter_upwards [h.low_flat hc hm, Ioc_mem_nhdsLT hc] with z hz hz'
    rw [hm]
    linarith [h.range_eq hc.le,h.range_eq hz'.1.le]

private theorem deriv_flip (h : Path f) {x : ℝ} (hx : 0 < -x) :
    HasDerivWithinAt (fun z => -high f (-z)) (mark f (-x)) (Ioi x) x := by
  have ht : Tendsto (fun z : ℝ => -z) (𝓝[>] x) (𝓝[<] (-x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact neg_lt_neg (show x < z from hz)
  have ha : HasDerivAt (fun z => -high f (-x) + mark f (-x) * (z-x)) (mark f (-x)) x := by
    simpa using ((((hasDerivAt_id' x).sub_const x).const_mul (mark f (-x))).const_add
      (-high f (-x)))
  apply ha.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp)
  filter_upwards [ht.eventually (h.left_affine hx)] with z hz
  rw [hz]
  ring

/-- A pathwise occupation identity, with no randomness or assumptions on excursions. -/
theorem integral (h : Path f) (hc : 0 < c) (hcd : c ≤ d) :
    (∫ x in c..d, mark f x) = high f d - high f c := by
  have hi : IntegrableOn (fun z => mark f (-z)) (Icc (-d) (-c)) volume := by
    exact Integrable.of_bound (h.mark_measurable.comp measurable_neg).aestronglyMeasurable 1
      (Eventually.of_forall fun z => mark_bound f (-z))
  have ht : ContinuousOn (fun z => -high f (-z)) (Icc (-d) (-c)) := by
    intro z hz
    exact ((h.high_cont (show 0 < -z by linarith [hz.2])).comp
      continuous_neg.continuousAt).neg.continuousWithinAt
  have hft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real
    (neg_le_neg hcd) ht (fun x hx => h.deriv_flip (by linarith [hx.2])) hi
  rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg] at hft
  linarith

assert_kernel_only mark_left
assert_kernel_only integral

end Path
end TetraStereo.Engine.RingSaddle.Extrema
end
