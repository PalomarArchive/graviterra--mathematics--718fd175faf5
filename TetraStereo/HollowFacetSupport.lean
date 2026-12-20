module

public import TetraStereo.HollowFacetPyramid
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-!
# The supported fibre estimate

Here h is the affine height divided by W / δ, and f the ordinary
fibre volume divided by |C₀| (W / δ)^r. The positive weights index
only the facets actually used in the supporting affine function.
-/

open MeasureTheory Set Module Finset
namespace Hollow.Facet

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {B : Set E} {f : E → ℝ}

/-- Local hypotheses on one active facet. -/
structure Peak (μ : Measure E) (B F : Set E) (a : E) (h : E →ᵃ[ℝ] ℝ) : Prop where
  convex : Convex ℝ F
  nonempty : F.Nonempty
  sub : F ⊆ B
  apex : a ∈ B
  closed : IsClosed (convexHull ℝ (insert a F))
  zero : ∀ y ∈ F, h y = 0
  pos : 0 < h a
  range : ∀ y ∈ B, h y ∈ Icc 0 (h a)
  volume : h a * μ.real B ≤ μ.real (convexHull ℝ (insert a F))
  chord : CapChord (finrank ℝ E) (μ.real B) (h a) (μ.restrict B) h

/-- A support inequality for an upper semicontinuous volume profile implies
the sharp integral bound. Equality is pointwise on the entire base,
forces a pyramid at every active facet, and identifies the height uniquely
when the power is greater than one. -/
theorem supported [Fintype ι] {w : ι → ℝ} {h : ι → E →ᵃ[ℝ] ℝ} {F : ι → Set E}
    {a : ι → E} {r : ℕ} (hn : 0 < finrank ℝ E) (hc : Convex ℝ B)
    (hi : (interior B).Nonempty) (hk : IsCompact B) (hw : 0 < μ.real B)
    (rows : ∀ i, Peak μ B (F i) (a i) (h i))
    (wp : ∀ i, 0 < w i) (wn : ∑ i, w i = 1)
    (usc : UpperSemicontinuousOn f B) (hf : IntegrableOn f B μ)
    (support : ∀ y ∈ B, f y ≤ (∑ i, w i * h i y)^(r+1)) :
    let n := finrank ℝ E
    let target := (n.factorial:ℝ) * (r+1).factorial / (n+r+1).factorial * μ.real B
    (∫ x in B, f x ∂μ) ≤ target ∧
    ((∫ x in B, f x ∂μ) = target →
      (∀ i, h i (a i) = 1 ∧ B = convexHull ℝ (insert (a i) (F i))) ∧
      (∀ y ∈ B, f y = (∑ i, w i * h i y)^(r+1)) ∧
      (1 < r+1 → ∀ y ∈ B, ∀ i, h i y = ∑ j, w j * h j y)) := by
  intro n target
  let v := fun i x => w i * (h i x)^(r+1)
  let m := fun x => ∑ i, v i x
  let L := fun x => ∑ i, w i * h i x
  have cv (i) : Continuous (v i) :=
    continuous_const.mul ((h i).continuous_of_finiteDimensional.pow _)
  have cm : Continuous m := continuous_finsetSum _ fun i _ => cv i
  have jj (x) (hx : x ∈ B) : L x^(r+1) ≤ m x := by
    simpa only [L, m, v, smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) (r+1)).map_sum_le
      (fun i _ => (wp i).le) wn (p := fun i => h i x)
      (fun i _ => ((rows i).range x hx).1)
  have ae : f ≤ᵐ[μ.restrict B] m := (ae_restrict_mem hk.measurableSet).mono
    (fun x hx => (support x hx).trans (jj x hx))
  have im : IntegrableOn m B μ := cm.continuousOn.integrableOn_compact hk
  have le := integral_mono_ae hf im ae
  have row (i) := pyramid_moment hn hc hi hk hw (rows i).convex (rows i).nonempty
    (rows i).sub (rows i).apex (rows i).closed (rows i).zero (rows i).pos
    (rows i).range (rows i).volume (rows i).chord r
  have single (i) (_ : i ∈ (univ : Finset ι)) :
      (∫ x in B, v i x ∂μ) ≤ w i * target := by
    unfold v
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (row i).1 (wp i).le
  have ew : (∑ i, w i * target) = target := by rw [← sum_mul, wn, one_mul]
  have em : (∫ x in B, m x ∂μ) = ∑ i, ∫ x in B, v i x ∂μ :=
    integral_finsetSum _ (f := v) fun i _ => (cv i).continuousOn.integrableOn_compact hk
  have tot := em.trans_le ((sum_le_sum single).trans_eq ew)
  refine ⟨le.trans tot, fun eq => ?_⟩
  have emt := le_antisymm tot (eq.symm.trans_le le)
  have eqm := (integral_eq_iff_of_ae_le hf im ae).mp (eq.trans emt.symm)
  have closed : IsClosed {x | x ∈ B ∧ m x ≤ f x} :=
    ((upperSemicontinuousOn_iff_isClosed_hypograph hk.isClosed).mp usc).preimage
      (continuous_id'.prodMk cm)
  have back := closed_full (μ := μ) hc hi closed (by
    filter_upwards [ae_restrict_mem hk.measurableSet, eqm] with x hx ex
    exact ⟨hx,ex.ge⟩)
  refine ⟨fun i => ?_, fun y hy => ?_, fun hr y hy i => ?_⟩
  · apply (row i).2
    have es := (sum_eq_sum_iff_of_le single).mp
      (em.symm.trans (emt.trans ew.symm)) i (mem_univ _)
    unfold v at es
    rw [integral_const_mul] at es
    exact mul_left_cancel₀ (wp i).ne' es
  · exact le_antisymm (support y hy) ((jj y hy).trans (back hy).2)
  · have ej := le_antisymm (jj y hy) ((back hy).2.trans (support y hy))
    apply ((strictConvexOn_pow hr).map_sum_eq_iff (fun j _ => wp j) wn
      (p := fun j => h j y) (fun j _ => ((rows j).range y hy).1)).mp _ i (mem_univ _)
    exact ej

end Hollow.Facet
assert_kernel_only Hollow.Facet.supported
#print axioms Hollow.Facet.supported
