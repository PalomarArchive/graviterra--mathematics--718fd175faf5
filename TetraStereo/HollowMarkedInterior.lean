module

public import TetraStereo.HollowMarkedLift

@[expose] public section

/-! Central sections at interior base points. -/
noncomputable section
open Set Filter MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k j : ℕ} {K : Set (Space k × Space j)} {a : Space k}

theorem fibre_open (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (ha : a ∈ interior (base K)) : (fibre (interior K) a).Nonempty := by
  obtain ⟨⟨x,u⟩,hx⟩ := full
  have he := AffineMap.lineMap_apply_one (k := ℝ) x a
  obtain ⟨s,hs,hm⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp ha) |>.exists_gt
  obtain ⟨⟨y,v⟩,hy,eq⟩ := hm
  change y = AffineMap.lineMap x a s at eq
  have seg : a ∈ openSegment ℝ x y := by
    rw [eq]
    nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) x a,← image_openSegment]
    exact ⟨1,Ioo_subset_openSegment ⟨zero_lt_one,hs⟩,he⟩
  obtain ⟨r,q,hr,hq,add,lin⟩ := seg
  have z := cv.combo_interior_self_mem_interior hx hy hr hq.le add
  change (r • x+q • y,r • u+q • v) ∈ interior K at z
  rw [lin] at z
  exact ⟨_,z⟩

theorem fibre_interior (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (ha : a ∈ interior (base K)) : interior (fibre K a) = fibre (interior K) a := by
  obtain ⟨t,ht⟩ := fibre_open cv full ha
  have h : (a,t) ∈ interior K := ht
  apply Subset.antisymm
  · intro z hz
    have he' := AffineMap.lineMap_apply_one (k := ℝ) t z
    obtain ⟨b,hb,mem⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he' |>.eventually_mem
      (mem_interior_iff_mem_nhds.mp hz) |>.exists_gt
    have seg' : z ∈ openSegment ℝ t (AffineMap.lineMap t z b) := by
      nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) t z,← image_openSegment]
      exact ⟨1,Ioo_subset_openSegment ⟨zero_lt_one,hb⟩,he'⟩
    obtain ⟨c,d,hc,hd,ad,ln⟩ := seg'
    have p := cv.combo_interior_self_mem_interior h
      (show (a,AffineMap.lineMap t z b) ∈ K from mem) hc hd.le ad
    change (c • a+d • a,c • t+d • AffineMap.lineMap t z b) ∈ interior K at p
    rw [← add_smul,ad,one_smul,ln] at p
    exact p
  · exact interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_const.prodMk continuous_id'))

theorem fibre_full (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (ha : a ∈ interior (base K)) : (interior (fibre K a)).Nonempty := by
  rw [fibre_interior cv full ha]
  exact fibre_open cv full ha

theorem mass_positive (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (ha : a ∈ interior (base K)) : 0 < mass K a := by
  have pos := isOpen_interior.measure_pos volume (fibre_full cv full ha)
  exact ENNReal.toReal_pos (pos.trans_le (measure_mono interior_subset)).ne'
    (compact hk a).measure_lt_top.ne

end Hollow.Marked
assert_kernel_only Hollow.Marked.fibre_full
assert_kernel_only Hollow.Marked.fibre_interior
#print axioms Hollow.Marked.fibre_interior
assert_kernel_only Hollow.Marked.fibre_open
assert_kernel_only Hollow.Marked.mass_positive
