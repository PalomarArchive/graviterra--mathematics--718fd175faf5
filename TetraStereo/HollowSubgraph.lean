module

public import TetraStereo.HollowMarkedSection

@[expose] public section

/-! A closed affine subgraph with two fibre coordinates. Lebesgue volume
and the mass at the marked point are the corresponding first moments. -/

noncomputable section
open Set MeasureTheory Filter AffineMap
namespace Hollow.Marked
open Diameter

def underHeight {X : Type*} (S : Set X) (g : X → ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ Icc 0 (g p.1)}

theorem underHeight_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hs : IsCompact S) {g : X → ℝ} (hg : Continuous g) :
    IsCompact (underHeight S g) := by
  obtain ⟨M,hm⟩ := (hs.image hg).bddAbove
  have closed : IsClosed (underHeight S g) :=
    (hs.isClosed.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hg.comp continuous_fst)))
  exact (hs.prod (isCompact_Icc (a := (0:ℝ)) (b := M))).of_isClosed_subset closed
    (fun x hx => ⟨hx.1,hx.2.1,hx.2.2.trans (hm (mem_image_of_mem g hx.1))⟩)

theorem underHeight_volume {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X]
    [SigmaFinite (volume : Measure X)] {S : Set X} (hs : IsCompact S)
    {g : X → ℝ} (hg : Continuous g) (nn : ∀ x ∈ S, 0 ≤ g x) :
    volume.real (underHeight S g) = ∫ x in S, g x := by
  have hm := (underHeight_compact hs hg).measurableSet
  let A := fun x => Prod.mk x ⁻¹' underHeight S g
  have hA : Measurable (fun x => volume (A x)) := measurable_measure_prodMk_left hm
  have eq (x) (hx : x ∈ S) : A x = Icc 0 (g x) := by
    ext t
    exact ⟨fun h => h.2, fun h => ⟨hx,h⟩⟩
  have emp (x) (hx : x ∉ S) : A x = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => hx h.1)
  have fin (x) : volume (A x) < ⊤ := by
    by_cases hx : x ∈ S
    · rw [eq x hx]; exact isCompact_Icc.measure_lt_top
    rw [emp x hx,measure_empty]
    exact ENNReal.zero_lt_top
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_apply hm]
  change (∫⁻ x, volume (A x)).toReal = _
  rw [← integral_toReal hA.aemeasurable (Eventually.of_forall fin),
    ← integral_indicator hs.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change volume.real (A x) = S.indicator g x
  by_cases hx : x ∈ S
  · rw [eq x hx,Real.volume_real_Icc_of_le (nn x hx),sub_zero,indicator_of_mem hx]
  rw [emp x hx,measureReal_empty,indicator_of_notMem hx]

variable {k : ℕ} {B : Set (Space k × ℝ)} {h : (Space k × ℝ) →ᵃ[ℝ] ℝ}

def graphBody (B : Set (Space k × ℝ)) (h : (Space k × ℝ) →ᵃ[ℝ] ℝ) :
    Set (Space k × Space 2) :=
  {p | (p.1,p.2 0) ∈ B ∧ p.2 1 ∈ Icc 0 (h (p.1,p.2 0))}

theorem graphBody_compact (hb : IsCompact B) (h : (Space k × ℝ) →ᵃ[ℝ] ℝ) :
    IsCompact (graphBody B h) := by
  let e : (Space k × Space 2) ≃ₜ ((Space k × ℝ) × ℝ) :=
    ((Homeomorph.refl (Space k)).prodCongr Homeomorph.finTwoArrow).trans
      (Homeomorph.prodAssoc _ _ _).symm
  exact e.isCompact_preimage.mpr (underHeight_compact hb h.continuous_of_finiteDimensional)

theorem graphBody_convex (cv : Convex ℝ B) (h : (Space k × ℝ) →ᵃ[ℝ] ℝ) :
    Convex ℝ (graphBody B h) := by
  rintro ⟨x,u⟩ ⟨hx,hu,ue⟩ ⟨y,v⟩ ⟨hy,hv,ve⟩ a b ha hb hab
  refine ⟨cv hx hy ha hb hab,add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv),?_⟩
  change a*u 1+b*v 1 ≤ h (a • (x,u 0)+b • (y,v 0))
  have e : h (a • (x,u 0)+b • (y,v 0)) = a*h (x,u 0)+b*h (y,v 0) := by
    rw [show a=1-b by linarith,← lineMap_apply_module,apply_lineMap,
      lineMap_apply_module,smul_eq_mul,smul_eq_mul]
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left ue ha) (mul_le_mul_of_nonneg_left ve hb)

theorem graphBody_base (nn : ∀ p ∈ B, 0 ≤ h p) :
    base (graphBody B h) = Prod.fst '' B := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,hp.1,rfl⟩
  rintro _ ⟨⟨x,t⟩,hp,rfl⟩
  exact ⟨(x,![t,0]),⟨hp,le_rfl,nn _ hp⟩,rfl⟩

theorem graphBody_volume (hb : IsCompact B) (nn : ∀ p ∈ B, 0 ≤ h p) :
    volume.real (graphBody B h) = ∫ p in B, h p := by
  let e : (Space k × Space 2) ≃ᵐ (Space k × ℝ × ℝ) :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.finTwoArrow
  let r : ((Space k × ℝ) × ℝ) ≃ᵐ (Space k × ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have ep : MeasurePreserving e volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have rp : MeasurePreserving r volume volume := volume_preserving_prodAssoc
  change volume.real (e ⁻¹' (r.symm ⁻¹' underHeight B h)) = _
  rw [measureReal_def,ep.measure_preimage_equiv,(rp.symm _).measure_preimage_equiv]
  exact underHeight_volume hb h.continuous_of_finiteDimensional nn

theorem graphBody_mass_at (hb : IsCompact B) (nn : ∀ p ∈ B, 0 ≤ h p)
    (x : Space k) : mass (graphBody B h) x = ∫ t in {t | (x,t) ∈ B}, h (x,t) := by
  let S := {t | (x,t) ∈ B}
  have hs : IsCompact S := (hb.image continuous_snd).of_isClosed_subset
    (hb.isClosed.preimage (continuous_const.prodMk continuous_id'))
    (fun t ht => ⟨(x,t),ht,rfl⟩)
  let g := fun t => h (x,t)
  have hg : Continuous g :=
    h.continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id')
  change volume.real (MeasurableEquiv.finTwoArrow ⁻¹' underHeight S g) = _
  rw [measureReal_def,(volume_preserving_finTwoArrow ℝ).measure_preimage_equiv]
  exact underHeight_volume hs hg (fun t ht => nn (x,t) ht)

theorem graphBody_mass (hb : IsCompact B) (nn : ∀ p ∈ B, 0 ≤ h p) :
    mass (graphBody B h) 0 = ∫ t in {t | (0,t) ∈ B}, h (0,t) :=
  graphBody_mass_at hb nn 0

end Hollow.Marked
assert_kernel_only Hollow.Marked.underHeight_compact
assert_kernel_only Hollow.Marked.underHeight_volume
assert_kernel_only Hollow.Marked.graphBody_compact
assert_kernel_only Hollow.Marked.graphBody_convex
assert_kernel_only Hollow.Marked.graphBody_base
assert_kernel_only Hollow.Marked.graphBody_volume
assert_kernel_only Hollow.Marked.graphBody_mass_at
assert_kernel_only Hollow.Marked.graphBody_mass
#print axioms Hollow.Marked.graphBody_volume
#print axioms Hollow.Marked.graphBody_mass
