module

public import TetraStereo.HollowBrunn
public import TetraStereo.HollowFacetExact
public import TetraStereo.HollowBerwald

@[expose] public section

/-! Discharge the nested Brunn–Minkowski premise for all positive-dimensional
coordinate spaces and deduce the factorial moment comparison for affine heights. -/
noncomputable section
open Set MeasureTheory Module
namespace Hollow.Facet
open Simplex

theorem nested_volume {n : ℕ} (hn : 0 < n) : NestedBM (volume : Measure (Vec n)) := by
  intro A D ha _ hp hd _ dn sub
  have an := dn.mono sub
  let a := (volume.real A) ^ (n:ℝ)⁻¹
  let b := (volume.real D) ^ (n:ℝ)⁻¹
  have ap : 0 < a := Real.rpow_pos_of_pos hp _
  have bp : 0 ≤ b := Real.rpow_nonneg measureReal_nonneg _
  have av : a^n = volume.real A := Real.rpow_inv_natCast_pow hp.le hn.ne'
  have bv : b^n = volume.real D := Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'
  rw [show finrank ℝ (Vec n) = n by simp [Vec]]
  refine ⟨b/a,div_nonneg bp ap.le,?_,?_⟩
  · rw [div_pow,← av,mul_div_cancel₀ _ (pow_pos ap n).ne',bv]
  intro s hs T ht mix
  have h := Slicing.weighted ha hd ht an dn (sub_nonneg.mpr hs.2) hs.1.le mix ap.le bp av.le bv.le
  rw [← av,← mul_pow,show a*(1-s+s*(b/a)) = (1-s)*a+s*b by field_simp]
  exact h

theorem concrete_moment {n : ℕ} (hn : 0 < n) {K : Set (Vec n)} (hk : IsCompact K)
    (cv : Convex ℝ K) (hw : 0 < volume.real K) {h : Vec n →ᵃ[ℝ] ℝ}
    (nn : ∀ x ∈ K, 0 ≤ h x) (pos : ∃ x ∈ K, 0 < h x)
    {M I : ℝ} (mass : M = (n.factorial : ℝ) * volume.real K)
    (first : I = ((n+1).factorial : ℝ) * ∫ x in K, h x) (hi : 0 < I) (r : ℕ) :
    M^r * (((n+r+1).factorial : ℝ) / (r+1).factorial * ∫ x in K, h x^(r+1))
      ≤ I^(r+1) := by
  obtain ⟨x,hx,hp⟩ := pos
  have ct := h.continuous_of_finiteDimensional
  obtain ⟨a,ha,max⟩ := hk.exists_isMaxOn ⟨x,hx⟩ ct.continuousOn
  have bm := chord_of_nested (nested_volume hn) hk cv hw nn ha
  rw [show finrank ℝ (Vec n) = n by simp [Vec]] at bm
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hk.measure_lt_top⟩
  exact factorial_comparison hw (hp.trans_le (max hx)) ct.measurable
    ((ae_restrict_mem hk.measurableSet).mono fun y hy => ⟨nn y hy,max hy⟩) bm mass first hi r

end Hollow.Facet
assert_kernel_only Hollow.Facet.nested_volume
assert_kernel_only Hollow.Facet.concrete_moment
#print axioms Hollow.Facet.concrete_moment
