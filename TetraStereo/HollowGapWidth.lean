module

public import TetraStereo.HollowSectionGap

@[expose] public section

/-!
# A narrow kernel image admits at most one interior integer

A primitive interval shorter than the width threshold either suffices for
a small appended quotient, or after a sign change its distances to the
interior integer satisfy 1/G < p ≤ q ≤ 1. The strict inequality gives
a strict first moment transfer without analyzing equality of lifted areas.
-/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k d : ℕ} {S : Set (Space k × Space d)} {K : Set (Space k × Space d)}
  (fs : S.Finite) (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ p.2 ∈ Lattice d)
  (ke : K = convexHull ℝ S) (hi : (0:Space k) ∈ interior (base K))
  {D G : ℝ}
  (wp : 0 < (k.factorial:ℝ) * volume.real (base K))
  (wd : (k.factorial:ℝ) * volume.real (base K) ≤ D)
  (nw : ¬WidthAt (fibre K 0) (1+2/D))

include fs lat ke hi wp wd nw in
theorem narrow :
    ∃ f : Space d →ₗ[ℝ] ℝ, f '' Lattice d = range Int.cast ∧
      Set.Subsingleton {z : ℤ | (z:ℝ) ∈ interior (f '' fibre K 0)} := by
  unfold WidthAt at nw
  push Not at nw
  obtain ⟨f,hf,short⟩ := nw
  have integral (x) (hx : x ∈ Lattice d) : ∃ z : ℤ, f x = z := by
    obtain ⟨z,hz⟩ := show f x ∈ range Int.cast by rw [←hf]; exact mem_image_of_mem _ hx
    exact ⟨z,hz.symm⟩
  have neg (x) (hx : x ∈ Lattice d) : ∃ z : ℤ, (-f) x = z := by
    obtain ⟨z,hz⟩ := integral x hx
    exact ⟨-z,by simp [hz]⟩
  have impossible (i j : ℤ) (ij : i < j)
      (pi : (i:ℝ) ∈ interior (f '' fibre K 0))
      (pj : (j:ℝ) ∈ interior (f '' fibre K 0)) : False := by
    obtain ⟨_,lt,⟨x,hx,rfl⟩⟩ :=
      (Filter.eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp pi)).exists_lt
    obtain ⟨_,gt,⟨y,hy,rfl⟩⟩ :=
      (Filter.eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp pj)).exists_gt
    obtain ⟨a,ha,al⟩ := fibre_gap fs lat ke hi (-f) neg (r := -i) ⟨x,hx,by simpa⟩
    obtain ⟨b,hb,bl⟩ := fibre_gap fs lat ke hi f integral (r := j) ⟨y,hy,gt⟩
    have gap : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    simp only [Int.cast_neg,LinearMap.neg_apply] at al
    have inv := one_div_le_one_div_of_le wp wd
    rw [show 2/D = 1/D + 1/D by ring] at short
    linarith only [short a ha b hb,al,bl,gap,inv]
  refine ⟨f,hf,?_⟩
  intro i pi j pj
  rcases lt_trichotomy i j with h|h|h
  · exact (impossible i j h pi pj).elim
  · exact h
  · exact (impossible j i h pj pi).elim

theorem single_interval {l r : ℝ} (gp : 0 < G) (long : 1+1/G < r-l)
    (one : Set.Subsingleton {z : ℤ | (z:ℝ) ∈ interior (Icc l r)}) :
    ∃ z : ℤ, 1/G < (z:ℝ)-l ∧ (z:ℝ)-l ≤ 1 ∧ 1/G < r-z ∧ r-z ≤ 1 := by
  rw [interior_Icc] at one
  let z := ⌊l⌋+1
  have left : l < (z:ℝ) := by unfold z; push_cast; exact Int.lt_floor_add_one l
  have lo : (z:ℝ)-l ≤ 1 := by unfold z; push_cast; linarith [Int.floor_le l]
  have right : (z:ℝ) < r := by linarith [one_div_pos.mpr gp]
  have up : r-z ≤ 1 := by
    by_contra! e
    have eq : z = z+1 := one (x := z) ⟨left,right⟩ (y := z+1)
      (by show (↑(z+1:ℤ) : ℝ) ∈ Ioo l r; push_cast; constructor <;> linarith)
    omega
  exact ⟨z,by linarith,lo,by linarith,up⟩

include fs lat ke hi wp wd nw in
theorem narrow_interval (gp : 0 < G) :
    ∃ f : Space d →ₗ[ℝ] ℝ, f '' Lattice d = range Int.cast ∧
      (volume.real (f '' fibre K 0) ≤ 1+1/G ∨
        ∃ (z : ℤ) (p q : ℝ), 1/G < p ∧ p ≤ q ∧ q ≤ 1 ∧
          f '' fibre K 0 = Icc ((z:ℝ)-p) ((z:ℝ)+q)) := by
  obtain ⟨f,hf,one⟩ := narrow fs lat ke hi wp wd nw
  have cp := (compact (ke.symm ▸ fs.isCompact_convexHull ℝ : IsCompact K) 0).image
    f.continuous_of_finiteDimensional
  have cv : Convex ℝ (fibre K 0) := by
    intro x hx y hy s t hs ht add
    have c : Convex ℝ K := ke.symm ▸ convex_convexHull ℝ S
    have h := c (show (0,x) ∈ K from hx) (show (0,y) ∈ K from hy) hs ht add
    change (s • (0:Space k) + t • (0:Space k),s • x + t • y) ∈ K at h
    simp only [smul_zero,add_zero] at h
    exact h
  obtain ⟨⟨a,u⟩,hu,eq⟩ := interior_subset hi
  change a = 0 at eq
  subst a
  have ne : (f '' fibre K 0).Nonempty := ⟨_,u,hu,rfl⟩
  let l := sInf (f '' fibre K 0)
  let r := sSup (f '' fibre K 0)
  have image : f '' fibre K 0 = Icc l r :=
    Subset.antisymm (fun _ h => ⟨csInf_le cp.bddBelow h,le_csSup cp.bddAbove h⟩)
      ((cv.linear_image f).ordConnected.out (cp.sInf_mem ne) (cp.sSup_mem ne))
  rcases le_or_gt (r-l) (1+1/G) with h|h
  · refine ⟨f,hf,Or.inl ?_⟩
    have le : l ≤ r := csInf_le cp.bddBelow (cp.sSup_mem ne)
    rwa [image,Real.volume_real_Icc_of_le le]
  rw [image] at one
  obtain ⟨z,lp,pu,lq,qu⟩ := single_interval gp h one
  rcases le_total ((z:ℝ)-l) (r-z) with pq|qp
  · exact ⟨f,hf,Or.inr ⟨z,(z:ℝ)-l,r-z,lp,pq,qu,by simpa using image⟩⟩
  have prim : (-f) '' Lattice d = range Int.cast := by
    have en : (-f) '' Lattice d = Neg.neg '' (f '' Lattice d) := by rw [image_image]; rfl
    rw [en,hf]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨-i,by simp⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨↑(-i),⟨-i,rfl⟩,by simp⟩
  refine ⟨-f,prim,Or.inr ⟨-z,r-z,(z:ℝ)-l,lq,qp,pu,?_⟩⟩
  have en : (-f) '' fibre K 0 = Neg.neg '' (f '' fibre K 0) := by rw [image_image]; rfl
  rw [en,image,Int.cast_neg]
  apply Subset.antisymm
  · rintro _ ⟨x,⟨xl,xr⟩,rfl⟩
    constructor <;> linarith
  rintro y ⟨yl,yr⟩
  exact ⟨-y,⟨by linarith,by linarith⟩,neg_neg y⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.narrow
#print axioms Hollow.Marked.narrow
assert_kernel_only Hollow.Marked.single_interval
#print axioms Hollow.Marked.single_interval
assert_kernel_only Hollow.Marked.narrow_interval
#print axioms Hollow.Marked.narrow_interval

namespace Hollow.Marked
theorem strict_new_mark {G D p q c A : ℝ} (gp : 0 < G) (gd : G ≤ D)
    (lo : 1/G < p) (pq : p ≤ q) (up : q ≤ 1) (slope : c*p ≤ 1)
    (lift : A*D ≤ (2*(p+q)+c*(q^2-p^2))*(G^2)^2) :
    A < (G*(G+1))^2 := by
  have pp := (one_div_pos.mpr gp).trans lo
  have left := (div_lt_iff₀ gp).mp lo
  have big : 1 < G := left.trans_le (mul_le_of_le_one_left gp.le (pq.trans up))
  have a : (2*(p+q)+c*(q^2-p^2))*p ≤ (p+1)^2 := by
    linarith only [mul_le_mul_of_nonneg_right slope
      (sub_nonneg.mpr (pow_le_pow_left₀ pp.le pq 2)),
      pow_le_pow_left₀ (add_nonneg pp.le (pp.le.trans pq)) (add_le_add_right up p) 2]
  have b : (2*(p+q)+c*(q^2-p^2))*G < (G+1)^2 := by
    apply (mul_lt_mul_iff_left₀ pp).mp
    linarith only [mul_le_mul_of_nonneg_right a gp.le,
      mul_pos (sub_pos.mpr left) (sub_pos.mpr ((pq.trans up).trans_lt big))]
  apply (mul_lt_mul_iff_left₀ (gp.trans_le gd)).mp
  linarith only [lift,mul_lt_mul_of_pos_right b (pow_pos gp 3),
    mul_le_mul_of_nonneg_left gd (sq_nonneg (G*(G+1)))]
end Hollow.Marked
assert_kernel_only Hollow.Marked.strict_new_mark
#print axioms Hollow.Marked.strict_new_mark

namespace Hollow.Marked
open Diameter
variable {k d : ℕ} {S : Set (Space k × Space d)} {K : Set (Space k × Space d)}
  {D G : ℝ}

def singletonMap (f : Space d →ₗ[ℝ] ℝ) : Space d →ₗ[ℝ] Space 1 := LinearMap.pi fun _ => f

theorem singleton_image (f : Space d →ₗ[ℝ] ℝ) (C : Set (Space d)) :
    singletonMap f '' C = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (f '' C) := by
  ext v
  change _ ↔ v 0 ∈ f '' C
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  rintro ⟨x,hx,e⟩
  exact ⟨x,hx,funext fun i => by rw [Subsingleton.elim i (0 : Fin 1)]; exact e⟩

theorem singleton_primitive (f : Space d →ₗ[ℝ] ℝ) (hf : f '' Lattice d = range Int.cast) :
    singletonMap f '' Lattice d = Lattice 1 := by
  rw [singleton_image,hf]
  ext v
  change v 0 ∈ range Int.cast ↔ v ∈ Lattice 1
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨fun _ => z,funext fun i => by rw [Subsingleton.elim i (0 : Fin 1)]; exact hz⟩
  rintro ⟨z,rfl⟩
  exact ⟨z 0,rfl⟩

theorem singleton_volume (f : Space d →ₗ[ℝ] ℝ) (C : Set (Space d)) :
    volume.real (singletonMap f '' C) = volume.real (f '' C) := by
  rw [singleton_image,measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal ((volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_equiv (f '' C))

/-- The rank-one lift, combined with a strict lower threshold for all
appended rank-one projections, forces the oriented long interval. -/
theorem narrow_extension (fs : S.Finite) (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ p.2 ∈ Lattice d)
    (ke : K = convexHull ℝ S) (hi : (0:Space k) ∈ interior (base K))
    (wp : 0 < (k.factorial:ℝ) * volume.real (base K))
    (wd : (k.factorial:ℝ) * volume.real (base K) ≤ D)
    (nw : ¬WidthAt (fibre K 0) (1+2/D)) (gp : 0 < G)
    (large : ∀ u : Space d →ₗ[ℝ] Space 1, u '' Lattice d = Lattice 1 →
       G*(G+1) < volume.real (u '' fibre K 0) * G^2) :
    ∃ u : Space d →ₗ[ℝ] Space 1, u '' Lattice d = Lattice 1 ∧
      ∃ (z : ℤ) (p q : ℝ), 1/G < p ∧ p ≤ q ∧ q ≤ 1 ∧
        u '' fibre K 0 = {x : Space 1 | x 0 ∈ Icc ((z:ℝ)-p) ((z:ℝ)+q)} := by
  obtain ⟨f,hf,h⟩ := narrow_interval fs lat ke hi wp wd nw gp
  have onto := singleton_primitive f hf
  refine ⟨_,onto,?_⟩
  rcases h with short|⟨z,p,q,lp,pq,qu,eq⟩
  · have high := large _ onto
    rw [singleton_volume] at high
    have low := mul_le_mul_of_nonneg_right short (sq_nonneg G)
    rw [show (1 + 1/G)*G^2 = G*(G+1) by field_simp] at low
    exact (high.not_ge low).elim
  refine ⟨z,p,q,lp,pq,qu,?_⟩
  rw [singleton_image,eq]
  rfl

end Hollow.Marked
assert_kernel_only Hollow.Marked.singleton_image
#print axioms Hollow.Marked.singleton_image
assert_kernel_only Hollow.Marked.singleton_primitive
#print axioms Hollow.Marked.singleton_primitive
assert_kernel_only Hollow.Marked.singleton_volume
#print axioms Hollow.Marked.singleton_volume
assert_kernel_only Hollow.Marked.narrow_extension
#print axioms Hollow.Marked.narrow_extension
