module

public import TetraStereo.HollowFacetCone

@[expose] public section

/-!
# Exact caps on pyramids

When the body is a pyramid on an active face the cap chord is an identity.
This removes all base Brunn–Minkowski input on simplices and intervals,
including the one-dimensional base of the narrow transfer.
-/

open MeasureTheory MeasureTheory.Measure Set Module AffineMap
namespace Hollow.Facet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {B F : Set E} {a : E} {h : E →ᵃ[ℝ] ℝ}

/-- Exact cap formula, including both endpoints. -/
theorem exact_cap (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : Convex ℝ F) (hf : F.Nonempty)
    (hz : ∀ y ∈ F, h y = 0) (ha : 0 < h a)
    (nn : ∀ x ∈ B, 0 ≤ h x) (hb : B = convexHull ℝ (insert a F))
    {t : ℝ} (ht : t ∈ Icc 0 (h a)) :
    cap (μ.restrict B) h t = μ.real B * (1 - t / h a)^(finrank ℝ E) := by
  let q := 1 - t / h a
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one ha).mpr ht.2)
  have hq1 : q ≤ 1 := sub_le_self _ (div_nonneg ht.1 ha.le)
  have id : B ∩ {x | t ≤ h x} = homothety a q '' B := by
    refine le_antisymm ?_ ?_
    · rw [hb]
      exact pyramid_cut hc hf hz ha
    rintro _ ⟨x,hx,rfl⟩
    rw [homothety_eq_lineMap]
    constructor
    · have cb : Convex ℝ B := hb.symm ▸ convex_convexHull ℝ _
      have ap : a ∈ B := by
        rw [hb]
        exact subset_convexHull ℝ _ (mem_insert _ _)
      exact cb.segment_subset ap hx (by rw [segment_eq_image_lineMap]; exact ⟨q,⟨hq,hq1⟩,rfl⟩)
    · change t ≤ h (lineMap a x q)
      rw [apply_lineMap, lineMap_apply_module, smul_eq_mul, smul_eq_mul,
        show 1 - q = t / h a by unfold q; ring, div_mul_cancel₀ _ ha.ne']
      exact le_add_of_nonneg_right (mul_nonneg hq (nn x hx))
  unfold cap
  rw [measureReal_restrict_apply (measurableSet_le measurable_const
    h.continuous_of_finiteDimensional.measurable), inter_comm, id, measureReal_def,
    addHaar_image_homothety, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (pow_nonneg hq _)]
  exact mul_comm _ _

/-- Base Brunn–Minkowski is unnecessary for pyramids. -/
theorem pyramid_chord (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : Convex ℝ F) (hf : F.Nonempty)
    (hz : ∀ y ∈ F, h y = 0) (ha : 0 < h a)
    (nn : ∀ x ∈ B, 0 ≤ h x) (hb : B = convexHull ℝ (insert a F)) :
    CapChord (finrank ℝ E) (μ.real B) (h a) (μ.restrict B) h := by
  intro t ht
  refine ⟨1 - t / h a, sub_nonneg.mpr ((div_le_one ha).mpr ht.2),
    exact_cap μ hc hf hz ha nn hb (Ioc_subset_Icc_self ht), fun s hs => ?_⟩
  rw [exact_cap μ hc hf hz ha nn hb (t := s*t) ⟨mul_nonneg hs.1.le ht.1.le,
    (mul_le_of_le_one_left ht.1.le hs.2).trans ht.2⟩,
    show 1 - s + s * (1 - t / h a) = 1 - s * t / h a by ring]


/-- A form of Brunn–Minkowski restricted to nested compact convex sets.
The common mass scale is that of the larger set. The target is any
measurable superset of the convex combinations, of finite measure. -/
def NestedBM (μ : Measure E) : Prop :=
  ∀ A D : Set E, IsCompact A → Convex ℝ A → 0 < μ.real A →
    IsCompact D → Convex ℝ D → D.Nonempty → D ⊆ A →
    ∃ g : ℝ, 0 ≤ g ∧ μ.real D = μ.real A * g^(finrank ℝ E) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ T : Set E, IsCompact T →
        (∀ x ∈ A, ∀ y ∈ D, (1-s) • x + s • y ∈ T) →
        μ.real A * (1-s+s*g)^(finrank ℝ E) ≤ μ.real T

omit [μ.IsAddHaarMeasure] in
/-- Only nested convex sets enter the Brunn–Minkowski step for the base. -/
theorem chord_of_nested (bm : NestedBM μ) (hb : IsCompact B) (cb : Convex ℝ B)
    (hw : 0 < μ.real B) (nn : ∀ x ∈ B, 0 ≤ h x) (ap : a ∈ B) :
    CapChord (finrank ℝ E) (μ.real B) (h a) (μ.restrict B) h := by
  let D := fun t => B ∩ h ⁻¹' Ici t
  have ck (t) : IsCompact (D t) :=
    hb.inter_right (isClosed_Ici.preimage h.continuous_of_finiteDimensional)
  have ce (t) : cap (μ.restrict B) h t = μ.real (D t) := by
    unfold cap
    rw [measureReal_restrict_apply (measurableSet_le measurable_const
      h.continuous_of_finiteDimensional.measurable), inter_comm]
    rfl
  intro t ht
  have cd : Convex ℝ (D t) := cb.inter ((convex_Ici t).affine_preimage h)
  obtain ⟨g,hg,eg,cmp⟩ := bm B (D t) hb cb hw (ck t) cd ⟨a,ap,ht.2⟩ inter_subset_left
  refine ⟨g,hg,(ce t).trans eg,fun s hs => ?_⟩
  rw [ce]
  apply cmp s hs _ (ck _)
  intro x hx y hy
  have pos := sub_nonneg.mpr hs.2
  refine ⟨cb hx hy.1 pos hs.1.le (by ring),?_⟩
  change s*t ≤ h ((1-s) • x + s • y)
  rw [← lineMap_apply_module, apply_lineMap, lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg pos (nn x hx)) (mul_le_mul_of_nonneg_left hy.2 hs.1.le)

end Hollow.Facet
assert_kernel_only Hollow.Facet.exact_cap
assert_kernel_only Hollow.Facet.pyramid_chord
assert_kernel_only Hollow.Facet.chord_of_nested
#print axioms Hollow.Facet.pyramid_chord
#print axioms Hollow.Facet.chord_of_nested
