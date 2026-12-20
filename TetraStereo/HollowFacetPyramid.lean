module

public import TetraStereo.HollowFacet
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# Geometry of the inscribed pyramid

The mass lost by cutting an affine cap is bounded below by the loss
in the pyramid on any convex subset of the zero face.
-/

open MeasureTheory MeasureTheory.Measure Set AffineMap Module
open scoped ENNReal

namespace Hollow.Facet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {B F : Set E} {a : E} {h : E →ᵃ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A cap of a pyramid is contained in a homothetic copy of it. -/
theorem pyramid_cut (hc : Convex ℝ F) (hf : F.Nonempty)
    (hz : ∀ y ∈ F, h y = 0) (ha : 0 < h a) {t : ℝ} :
    let P := convexHull ℝ (insert a F)
    P ∩ {x | t ≤ h x} ⊆ homothety a (1 - t / h a) '' P := by
  dsimp
  rw [convexHull_insert hf, hc.convexHull_eq, convexJoin_singleton_left]
  rintro x ⟨hx, hx'⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  rw [segment_eq_image_lineMap] at hxy
  obtain ⟨b,hb,rfl⟩ := hxy
  change t ≤ h (lineMap a y b) at hx'
  rw [apply_lineMap, lineMap_apply_module, hz y hy, smul_eq_mul, smul_zero, add_zero] at hx'
  let q := 1 - t / h a
  have hbq : b ≤ q := by
    unfold q
    rw [le_sub_comm, div_le_iff₀ ha]
    exact hx'
  obtain ⟨c,hc',hcq⟩ : ∃ c ∈ Icc (0:ℝ) 1, q*c = b := by
    rcases (hb.1.trans hbq).eq_or_lt with h0 | h0
    · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by rw [mul_zero]; exact le_antisymm hb.1 (hbq.trans_eq h0.symm)⟩
    exact ⟨b/q, ⟨div_nonneg hb.1 h0.le, (div_le_one h0).mpr hbq⟩, mul_div_cancel₀ b h0.ne'⟩
  refine ⟨homothety a c y, mem_iUnion₂.mpr ⟨y,hy,?_⟩, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨c,hc',rfl⟩
  · rw [← homothety_mul_apply, show (1 - t / h a)*c = b from hcq, homothety_eq_lineMap]

omit [FiniteDimensional ℝ E] in
/-- A closed set containing almost every point of a full-dimensional
convex body contains every point, including its boundary. -/
theorem closed_full (hc : Convex ℝ B) (hi : (interior B).Nonempty) {P : Set E}
    (hp : IsClosed P) (hae : ∀ᵐ x ∂μ.restrict B, x ∈ P) : B ⊆ P := by
  have hsub : interior B ⊆ P := by
    have hu : (interior B ∩ Pᶜ) = ∅ :=
      (isOpen_interior.inter hp.isOpen_compl).eq_empty_of_measure_zero
        (measure_mono_null (μ := μ) (inter_subset_inter_left Pᶜ (interior_subset : interior B ⊆ B)) (by
            rw [inter_comm, ← Measure.restrict_apply hp.measurableSet.compl]
            exact hae))
    exact fun x hx => by
      by_contra hh
      exact (show x ∈ (∅ : Set E) by rw [← hu]; exact ⟨hx,hh⟩).elim
  have hl := closure_minimal hsub hp
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi] at hl
  exact subset_closure.trans hl

/-- Cutting off an actual inscribed pyramid gives the comparison slab. -/
theorem slab_of_pyramid (hc : Convex ℝ F) (hf : F.Nonempty)
    (hz : ∀ y ∈ F, h y = 0) (ha : 0 < h a) (hb : μ B ≠ ∞)
    (sub : convexHull ℝ (insert a F) ⊆ B)
    (vol : h a * μ.real B ≤ μ.real (convexHull ℝ (insert a F))) :
    Slab (finrank ℝ E) (μ.real B) (h a) (μ.restrict B) h := by
  intro t ht
  let P := convexHull ℝ (insert a F)
  let A := {x | t ≤ h x}
  let q := 1 - t / h a
  have hm : MeasurableSet A := measurableSet_le measurable_const h.continuous_of_finiteDimensional.measurable
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one ha).mpr ht.2)
  have hq' : q ≤ 1 := sub_le_self _ (div_nonneg ht.1.le ha.le)
  have hfP := measure_ne_top_of_subset sub hb
  have key : μ.real (P ∩ A) ≤ q^(finrank ℝ E) * μ.real P := by
    have cut : P ∩ A ⊆ homothety a q '' P := pyramid_cut hc hf hz ha
    have hh : μ (homothety a q '' P) ≠ ∞ := by
      rw [addHaar_image_homothety]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfP
    apply (measureReal_mono cut hh).trans_eq
    rw [measureReal_def, addHaar_image_homothety, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hq _)]
    rfl
  have hdiff : μ.real (P \ A) ≤ μ.real (B \ A) := measureReal_mono
    (sdiff_subset_sdiff_left sub) (measure_ne_top_of_subset sdiff_subset hb)
  have hm' := mul_le_mul_of_nonneg_left vol
    (sub_nonneg.mpr (pow_le_one₀ hq hq' (n := finrank ℝ E)))
  unfold cap
  rw [measureReal_restrict_apply hm, inter_comm]
  change μ.real (B ∩ A) ≤ μ.real B * (1 - h a * (1 - q^(finrank ℝ E)))
  change (1-q^(finrank ℝ E)) * (h a * μ.real B) ≤ (1-q^(finrank ℝ E)) * μ.real P at hm'
  linarith only [key, hdiff, hm', measureReal_inter_add_sdiff hm hb,
    measureReal_inter_add_sdiff hm (show μ P ≠ ∞ from hfP)]

/-- The comparison and its geometric rigidity for a single face. The volume
hypothesis is a lower bound on an inscribed pyramid, independent of moments. -/
theorem pyramid_moment (hn : 0 < finrank ℝ E) (hc : Convex ℝ B)
    (hi : (interior B).Nonempty) (hk : IsCompact B) (hw : 0 < μ.real B)
    (cf : Convex ℝ F) (hf : F.Nonempty) (sub : F ⊆ B) (ap : a ∈ B)
    (hp : IsClosed (convexHull ℝ (insert a F)))
    (hz : ∀ y ∈ F, h y = 0) (ha : 0 < h a) (hh : ∀ y ∈ B, h y ∈ Icc 0 (h a))
    (vol : h a * μ.real B ≤ μ.real (convexHull ℝ (insert a F)))
    (bm : CapChord (finrank ℝ E) (μ.real B) (h a) (μ.restrict B) h) (r : ℕ) :
    let n := finrank ℝ E
    let target := (n.factorial:ℝ) * (r+1).factorial / (n+r+1).factorial * μ.real B
    (∫ x in B, h x^(r+1) ∂μ) ≤ target ∧
    ((∫ x in B, h x^(r+1) ∂μ) = target → h a = 1 ∧ B = convexHull ℝ (insert a F)) := by
  let : IsFiniteMeasure (μ.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hb := hk.measure_lt_top (μ := μ) |>.ne
  have hs := convexHull_min (insert_subset ap sub) hc
  have slab := slab_of_pyramid cf hf hz ha hb hs vol
  have ev : ∀ᵐ y ∂μ.restrict B, h y ∈ Icc 0 (h a) :=
    (ae_restrict_mem hk.measurableSet).mono hh
  obtain ⟨le,eq⟩ := moment hn hw ha h.continuous_of_finiteDimensional.measurable ev bm slab r
  refine ⟨le, fun e => ⟨eq e, le_antisymm (closed_full (μ := μ) hc hi hp ?_) hs⟩⟩
  rw [eq e, one_mul] at vol
  have null : μ (B \ convexHull ℝ (insert a F)) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset hb),
      measureReal_sdiff hs hp.measurableSet hb]
    exact sub_eq_zero.mpr (le_antisymm vol (measureReal_mono hs hb))
  rw [ae_restrict_iff' hk.measurableSet, ae_iff]
  simpa [Set.sdiff_eq, Set.ofPred_and] using! null

end Hollow.Facet

assert_kernel_only Hollow.Facet.pyramid_cut
assert_kernel_only Hollow.Facet.closed_full
assert_kernel_only Hollow.Facet.slab_of_pyramid
assert_kernel_only Hollow.Facet.pyramid_moment
#print axioms Hollow.Facet.pyramid_moment
