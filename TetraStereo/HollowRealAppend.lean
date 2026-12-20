module

public import TetraStereo.HollowMarkedInterior

@[expose] public section

/-!
# Appending a scalar integral functional

The scalar realization has the product grid and preserves the projected
base. At any interior point of that base the open scalar interval lies in
the ordinary interior of the image. No uniqueness of the lattice mark or
full-dimensionality of an individual projected face is assumed.
-/

noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k d : ℕ} {K : Set (Space k × Space d)} {a : Space k} {z : ℝ}

def realMap (k : ℕ) (l : Space d →ₗ[ℝ] ℝ) : Space k × Space d →ₗ[ℝ] Space k × ℝ :=
  LinearMap.id.prodMap l

def realAppend (K : Set (Space k × Space d)) (l : Space d →ₗ[ℝ] ℝ) :=
  (fun p : Space k × Space d => (p.1,l p.2)) '' K

theorem realAppend_base (K : Set (Space k × Space d)) (l : Space d →ₗ[ℝ] ℝ) :
    Prod.fst '' realAppend K l = base K := by
  unfold realAppend base
  rw [image_image]

theorem realAppend_fibre (K : Set (Space k × Space d)) (l : Space d →ₗ[ℝ] ℝ)
    (a : Space k) :
    {t : ℝ | (a,t) ∈ realAppend K l} = l '' fibre K a := by
  ext t
  constructor
  · rintro ⟨⟨b,y⟩,hy,e⟩
    change (b,l y) = (a,t) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨y,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨(a,y),hy,rfl⟩

theorem realAppend_grid (k : ℕ) (l : Space d →ₗ[ℝ] ℝ)
    (hl : l '' Lattice d = range Int.cast) :
    (fun p : Space k × Space d => (p.1,l p.2)) '' (Lattice k ×ˢ Lattice d) =
      Chord.grid (Lattice k) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    obtain ⟨m,hm⟩ := show l y ∈ range Int.cast by rw [← hl]; exact mem_image_of_mem _ hy
    exact ⟨hx,m,hm.symm⟩
  rintro ⟨x,t⟩ ⟨hx,m,hm⟩
  obtain ⟨y,hy,ey⟩ := show (m:ℝ) ∈ l '' Lattice d by rw [hl]; exact mem_range_self _
  exact ⟨(x,y),⟨hx,hy⟩,Prod.ext rfl (ey.trans hm.symm)⟩

theorem realMap_surjective (k : ℕ) (l : Space d →ₗ[ℝ] ℝ)
    (hl : l '' Lattice d = range Int.cast) : Function.Surjective (realMap k l) := by
  obtain ⟨y,_,he⟩ := show (1:ℝ) ∈ l '' Lattice d by rw [hl]; exact ⟨1,by simp⟩
  rintro ⟨x,t⟩
  refine ⟨(x,t • y),Prod.ext rfl ?_⟩
  change l (t • y) = t
  rw [map_smul,he,smul_eq_mul,mul_one]

theorem realAppend_compact (hk : IsCompact K) (l : Space d →ₗ[ℝ] ℝ) :
    IsCompact (realAppend K l) :=
  hk.image (realMap k l).continuous_of_finiteDimensional

theorem realAppend_convex (cv : Convex ℝ K) (l : Space d →ₗ[ℝ] ℝ) :
    Convex ℝ (realAppend K l) := cv.linear_image (realMap k l)

theorem realAppend_full (full : (interior K).Nonempty)
    (l : Space d →ₗ[ℝ] ℝ) (hl : l '' Lattice d = range Int.cast) :
    (interior (realAppend K l)).Nonempty :=
  (full.image (realMap k l)).mono
    (((realMap k l).isOpenMap_of_finiteDimensional
      (realMap_surjective k l hl)).image_interior_subset K)

/-- The mark may have arbitrary real coordinates. -/
theorem realAppend_interior (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (ha : a ∈ interior (base K)) (l : Space d →ₗ[ℝ] ℝ)
    (hl : l '' Lattice d = range Int.cast) (hz : z ∈ interior (l '' fibre K a)) :
    (a,z) ∈ interior (realAppend K l) := by
  obtain ⟨x,hx⟩ := fibre_open cv full ha
  have inside : (a,l x) ∈ interior (realAppend K l) :=
    ((realMap k l).isOpenMap_of_finiteDimensional (realMap_surjective k l hl)).image_interior_subset
      K ⟨(a,x),hx,rfl⟩
  rw [← realAppend_fibre] at hz
  have he := AffineMap.lineMap_apply_one (k := ℝ) (l x) z
  obtain ⟨b,hb,mem⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp hz) |>.exists_gt
  have seg : z ∈ openSegment ℝ (l x) (AffineMap.lineMap (l x) z b) := by
    nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) (l x) z,← image_openSegment]
    exact ⟨1,Ioo_subset_openSegment ⟨zero_lt_one,hb⟩,he⟩
  obtain ⟨r,s,hr,hs,add,eq⟩ := seg
  have p := (realAppend_convex cv l).combo_interior_self_mem_interior inside
    (show (a,AffineMap.lineMap (l x) z b) ∈ realAppend K l from mem) hr hs.le add
  change (r • a+s • a,r • l x+s • AffineMap.lineMap (l x) z b) ∈ _ at p
  rwa [← add_smul,add,one_smul,eq] at p

theorem realAppend_mark (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (ha : (0 : Space k) ∈ interior (base K)) (l : Space d →ₗ[ℝ] ℝ)
    (hl : l '' Lattice d = range Int.cast)
    {G p q : ℝ} (gp : 0 < G) (hp : 1/G < p) (pq : p ≤ q)
    (m : ℤ) (he : l '' fibre K 0 = Icc ((m:ℝ)-p) ((m:ℝ)+q)) :
    ((0 : Space k),(m:ℝ)) ∈ interior (realAppend K l) := by
  refine realAppend_interior cv full ha l hl ?_
  have pp := (one_div_pos.mpr gp).trans hp
  rw [he,interior_Icc]
  exact ⟨sub_lt_self _ pp,lt_add_of_pos_right _ (pp.trans_le pq)⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.realAppend_base
#print axioms Hollow.Marked.realAppend_base
assert_kernel_only Hollow.Marked.realAppend_fibre
#print axioms Hollow.Marked.realAppend_fibre
assert_kernel_only Hollow.Marked.realAppend_grid
#print axioms Hollow.Marked.realAppend_grid
assert_kernel_only Hollow.Marked.realMap_surjective
#print axioms Hollow.Marked.realMap_surjective
assert_kernel_only Hollow.Marked.realAppend_compact
#print axioms Hollow.Marked.realAppend_compact
assert_kernel_only Hollow.Marked.realAppend_convex
#print axioms Hollow.Marked.realAppend_convex
assert_kernel_only Hollow.Marked.realAppend_full
#print axioms Hollow.Marked.realAppend_full
assert_kernel_only Hollow.Marked.realAppend_interior
#print axioms Hollow.Marked.realAppend_interior
assert_kernel_only Hollow.Marked.realAppend_mark
#print axioms Hollow.Marked.realAppend_mark

namespace Hollow.Marked
open Diameter
variable {k d : ℕ} {K : Set (Space k × Space d)}

theorem join_integral (B : Set (Space k × ℝ)) (h : Space (k+1) → ℝ) :
    (∫ y in Diameter.join k '' B, h y) = ∫ p in B, h (Diameter.join k p) := by
  let e := (MeasurableEquiv.prodComm : (Space k × ℝ) ≃ᵐ (ℝ × Space k))
  have p : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have m : MeasurePreserving (e.trans (Simplex.split k)) volume volume :=
    (Simplex.split_preserves k).comp p
  exact m.setIntegral_image_emb (e.trans (Simplex.split k)).measurableEmbedding h B

theorem realAppend_join_grid (k : ℕ) (l : Space d →ₗ[ℝ] ℝ)
    (hl : l '' Lattice d = range Int.cast) :
    ((Diameter.join k).toLinearMap.comp (realMap k l)) '' (Lattice k ×ˢ Lattice d) =
      Diameter.Lattice (k+1) := by
  change (fun p : Space k × Space d => Diameter.join k (p.1,l p.2)) '' _ = _
  rw [← image_image,realAppend_grid k l hl]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (join_grid x).mpr hx
  intro y hy
  obtain ⟨x,rfl⟩ := (Diameter.join k).surjective y
  exact ⟨x,(join_grid x).mp hy,rfl⟩

/-- Any strict affine integral bound on the scalar realization produces a
genuine rank-(k+1) lattice map, an interior lattice mark and the same bound. -/
theorem realAppend_strict (l : Space d →ₗ[ℝ] ℝ) (hl : l '' Lattice d = range Int.cast)
    (m : ℤ) (hi : ((0:Space k),(m:ℝ)) ∈ interior (realAppend K l)) {T : ℝ}
    (strict : ∀ h : (Space k × ℝ) →ᵃ[ℝ] ℝ, h (0,(m:ℝ)) = 1 →
      (∀ y ∈ realAppend K l, 0 ≤ h y) →
        ((k+2).factorial:ℝ) * (∫ y in realAppend K l, h y) < T) :
    ∃ u : (Space k × Space d) →ₗ[ℝ] Space (k+1),
      u '' (Lattice k ×ˢ Lattice d) = Diameter.Lattice (k+1) ∧
      ∃ a ∈ Diameter.Lattice (k+1), a ∈ interior (u '' K) ∧
        ∀ h : Space (k+1) →ᵃ[ℝ] ℝ, h a = 1 → (∀ y ∈ u '' K, 0 ≤ h y) →
          ((k+2).factorial:ℝ) * (∫ y in u '' K, h y) < T := by
  let u := (Diameter.join k).toLinearMap.comp (realMap k l)
  let b : Space k × ℝ := (0,(m:ℝ))
  have ub : u '' K = Diameter.join k '' realAppend K l := by
    unfold realAppend
    rw [image_image]
    rfl
  refine ⟨u,realAppend_join_grid k l hl,Diameter.join k b,
    (join_grid b).mpr ⟨⟨0,by ext; simp [b]⟩,m,rfl⟩,?_,?_⟩
  · rw [ub]
    have e : Diameter.join k '' interior (realAppend K l) =
        interior (Diameter.join k '' realAppend K l) :=
      (Diameter.join k).toContinuousLinearEquiv.toHomeomorph.image_interior _
    rw [← e]
    exact mem_image_of_mem _ hi
  intro h he nn
  rw [ub,join_integral]
  rw [ub] at nn
  exact strict (h.comp (Diameter.join k).toLinearMap.toAffineMap) he
    (fun y hy => nn _ (mem_image_of_mem _ hy))

end Hollow.Marked
assert_kernel_only Hollow.Marked.join_integral
#print axioms Hollow.Marked.join_integral
assert_kernel_only Hollow.Marked.realAppend_join_grid
#print axioms Hollow.Marked.realAppend_join_grid
assert_kernel_only Hollow.Marked.realAppend_strict
#print axioms Hollow.Marked.realAppend_strict
