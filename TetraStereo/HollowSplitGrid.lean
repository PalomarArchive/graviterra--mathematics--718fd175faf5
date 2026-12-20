module

public import TetraStereo.HollowProjection
public import TetraStereo.HollowDiameterSplit

@[expose] public section

/-! A lattice-surjective map splits into product coordinates. Successively
remove primitive kernel axes, then compare the resulting chart to the
coordinate splitting to obtain exact preservation of Lebesgue volume. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k d : ℕ}

/-- Any nonzero integral kernel has a primitive vector. -/
theorem primitive_kernel (π : Space (k+d+1) →ₗ[ℝ] Space k)
    (onto : π '' Diameter.Lattice (k+d+1) = Lattice k) :
    ∃ v, Primitive v ∧ π v = 0 := by
  classical
  obtain ⟨x,hx,ex,nz⟩ := Simplex.proper_kernel π onto (by omega)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let P := fun n : ℕ => 0 < n ∧ ∃ y ∈ Diameter.Lattice (k+d+1), π y = 0 ∧ y i = n
  have code (y) (hy : y ∈ Diameter.Lattice (k+d+1)) (ey : π y = 0) (p : 0 < y i) :
      ∃ n, P n ∧ y i = n := by
    obtain ⟨z,hz⟩ := hy
    have zc : (z i:ℝ) = y i := congrFun hz i
    have zi : 0 < z i := by rw [←zc] at p; exact_mod_cast p
    have eq : y i = (z i).toNat := by rw [←zc,←Int.cast_natCast,Int.toNat_of_nonneg zi.le]
    exact ⟨(z i).toNat,⟨by omega,y,⟨z,hz⟩,ey,eq⟩,eq⟩
  have hs : ∃ n, P n := by
    rcases lt_or_gt_of_ne hi with h|h
    · obtain ⟨n,hn,_⟩ := code (-x) ((neg_integral _).mpr hx) (by simp [ex]) (by simpa)
      exact ⟨n,hn⟩
    obtain ⟨n,hn,_⟩ := code x hx ex h
    exact ⟨n,hn⟩
  obtain ⟨hn,v,hv,ev,eq⟩ := Nat.find_spec hs
  have vp : 0 < v i := by rw [eq]; exact_mod_cast hn
  refine ⟨v,⟨hv,fun h => vp.ne' (congrFun h i),fun r hr => ⟨⌊r⌋,?_⟩⟩,ev⟩
  refine le_antisymm ?_ (Int.floor_le r)
  by_contra! lt
  let t := r - (⌊r⌋ : ℝ)
  have pos : 0 < t := sub_pos.mpr lt
  have mem : t • v ∈ Diameter.Lattice (k+d+1) := by
    unfold t
    rw [sub_smul]
    obtain ⟨u,hu⟩ := hr
    obtain ⟨w,hw⟩ := hv
    rw [←hu,←hw]
    exact ⟨fun j => u j - ⌊r⌋ * w j,by ext; simp⟩
  obtain ⟨m,hm,em⟩ := code _ mem (by rw [map_smul,ev,smul_zero]) (mul_pos pos vp)
  have le : (Nat.find hs:ℝ) ≤ m := by exact_mod_cast Nat.find_min' hs hm
  rw [←eq,←em,Pi.smul_apply,smul_eq_mul] at le
  exact le.not_gt (mul_lt_of_lt_one_left vp (by unfold t; linarith [Int.lt_floor_add_one r]))

def cutMeas (k d : ℕ) : Space (k+d) ≃ᵐ (Space k × Space d) :=
  (MeasurableEquiv.arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin d => ℝ))

def cut (k d : ℕ) : Space (k+d) ≃ₗ[ℝ] (Space k × Space d) where
  toEquiv := (cutMeas k d).toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_preserves (k d : ℕ) : MeasurePreserving (cutMeas k d) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin d => ℝ)).comp
    (volume_preserving_arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id _))

theorem cut_grid (x : Space (k+d)) :
    cut k d x ∈ Lattice k ×ˢ Lattice d ↔ x ∈ Diameter.Lattice (k+d) := by
  constructor
  · rintro ⟨⟨z,hz⟩,⟨w,hw⟩⟩
    refine ⟨fun i => Sum.elim z w (finSumFinEquiv.symm i),?_⟩
    ext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := k) (n := d)).surjective i
    simp only [Equiv.symm_apply_apply]
    cases j with
    | inl j => exact congrFun hz j
    | inr j => exact congrFun hw j
  rintro ⟨z,rfl⟩
  exact ⟨⟨fun i => z (finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin d)),rfl⟩,
    ⟨fun i => z (finSumFinEquiv (Sum.inr i : Fin k ⊕ Fin d)),rfl⟩⟩

theorem split_mass (e : Space (k+d) ≃ₗ[ℝ] (Space k × Space d))
    (grid : ∀ x, e x ∈ Lattice k ×ˢ Lattice d ↔ x ∈ Diameter.Lattice (k+d))
    (P : Set (Space (k+d))) : volume (e '' P) = volume P := by
  let A := e.trans (cut k d).symm
  have z : Integral A := by
    intro x
    rw [← cut_grid (k:=k) (d:=d)]
    change cut k d ((cut k d).symm (e x)) ∈ _ ↔ _
    rw [LinearEquiv.apply_symm_apply,grid]
  have eq : A '' P = cutMeas k d ⁻¹' (e '' P) := by
    change (cutMeas k d).symm ∘ e '' P = _
    rw [image_comp,MeasurableEquiv.image_symm]
  rw [←z.mass P,eq,(cut_preserves k d).measure_preimage_equiv]

end Hollow.Marked
assert_kernel_only Hollow.Marked.primitive_kernel
#print axioms Hollow.Marked.primitive_kernel
assert_kernel_only Hollow.Marked.cut_preserves
#print axioms Hollow.Marked.cut_preserves
assert_kernel_only Hollow.Marked.cut_grid
#print axioms Hollow.Marked.cut_grid
assert_kernel_only Hollow.Marked.split_mass
#print axioms Hollow.Marked.split_mass

namespace Hollow.Marked
open Diameter
variable {k d : ℕ}

/-- Remove one kernel axis without changing the output projection. -/
theorem peel (π : Space (k+d+1) →ₗ[ℝ] Space k)
    (onto : π '' Diameter.Lattice (k+d+1) = Lattice k) :
    ∃ a : Space (k+d+1) ≃ₗ[ℝ] (Space (k+d) × ℝ),
      (∀ x, a x ∈ Chord.grid (Diameter.Lattice (k+d)) ↔ x ∈ Diameter.Lattice (k+d+1)) ∧
      ∃ g : Space (k+d) →ₗ[ℝ] Space k,
        g '' Diameter.Lattice (k+d) = Lattice k ∧ ∀ x, g (a x).1 = π x := by
  obtain ⟨v,hv,ev⟩ := primitive_kernel π onto
  obtain ⟨e,he,axis⟩ := adapt hv 0
  let a := adapted e
  have av : a v = (0,1) := by
    apply (Diameter.join (k+d)).injective
    rw [show Diameter.join (k+d) (a v) = e v by simp [a,adapted],axis]
    ext i
    cases i using Fin.cases <;> simp [join_zero,join_succ]
  let g := (π.comp a.symm.toLinearMap).comp (LinearMap.inl ℝ (Space (k+d)) ℝ)
  have fact (x) : g (a x).1 = π x := by
    have id : ((a x).1,(0:ℝ)) = a (x - (a x).2 • v) := by
      rw [map_sub,map_smul,av]
      ext <;> simp
    change π (a.symm ((a x).1,(0:ℝ))) = _
    rw [id,LinearEquiv.symm_apply_apply,map_sub,map_smul,ev,smul_zero,sub_zero]
  refine ⟨a,adapted_grid he,g,?_,fact⟩
  rw [←onto]
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨a.symm (y,0),(adapted_grid he _).mp ?_,rfl⟩
    change a (a.symm (y,0)) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨hy,0,by simp⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(a x).1,((adapted_grid he x).mpr hx).1,fact x⟩

theorem split_grid (π : Space (k+d) →ₗ[ℝ] Space k)
    (onto : π '' Diameter.Lattice (k+d) = Lattice k) :
    ∃ e : Space (k+d) ≃ₗ[ℝ] (Space k × Space d),
      (∀ x, (e x).1 = π x) ∧ (∀ x, e x ∈ Lattice k ×ˢ Lattice d ↔ x ∈ Diameter.Lattice (k+d)) := by
  induction d with
  | zero =>
    obtain ⟨σ,inv,_⟩ := Simplex.split_lattice π onto
    have sur : Function.Surjective π := fun y => ⟨σ y,inv y⟩
    have inj : Function.Injective π := LinearMap.injective_iff_surjective.mpr sur
    let e := (LinearEquiv.ofBijective π ⟨inj,sur⟩).trans
      (LinearEquiv.prodUnique (R := ℝ) (M := Space k) (M₂ := Space 0)).symm
    refine ⟨e,fun _ => rfl,fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨y,hy,h⟩ := show π x ∈ π '' Diameter.Lattice (k+0) by rw [onto];exact hx.1
      rwa [←inj h]
    intro hx
    refine ⟨?_,⟨0,Subsingleton.elim _ _⟩⟩
    exact show π x ∈ Lattice k by rw [←onto]; exact mem_image_of_mem _ hx
  | succ d ih =>
    obtain ⟨a,ha,g,onto',fact⟩ := peel (d:=d) π onto
    obtain ⟨b,hb,grid⟩ := ih g onto'
    let f := b.prodCongr (LinearEquiv.refl ℝ ℝ)
    let u := LinearEquiv.prodAssoc ℝ (Space k) (Space d) ℝ
    let t := (LinearEquiv.refl ℝ (Space k)).prodCongr (Diameter.join d)
    let e := ((a.trans f).trans u).trans t
    refine ⟨e,fun x => (hb (a x).1).trans (fact x),fun x => ?_⟩
    change ((b (a x).1).1 ∈ Lattice k ∧
      Diameter.join d ((b (a x).1).2,(a x).2) ∈ Diameter.Lattice (d+1)) ↔ _
    rw [join_grid]
    refine Iff.trans ?_ (ha x)
    change (_ ∧ (b (a x).1).2 ∈ Lattice d ∧ ∃ z : ℤ, (a x).2 = z) ↔
      ((a x).1 ∈ Diameter.Lattice (k+d) ∧ ∃ z : ℤ, (a x).2 = z)
    rw [← and_assoc]
    exact and_congr (grid (a x).1) Iff.rfl

/-- Lattice-adapted coordinates preserve volume for every input set,
and the first factor is exactly the given projection. -/
theorem split_projection (π : Space (k+d) →ₗ[ℝ] Space k)
    (onto : π '' Diameter.Lattice (k+d) = Lattice k) :
    ∃ e : Space (k+d) ≃ₗ[ℝ] (Space k × Space d),
      (∀ x, (e x).1 = π x) ∧
      e '' Diameter.Lattice (k+d) = Lattice k ×ˢ Lattice d ∧
      ∀ P : Set (Space (k+d)), volume (e '' P) = volume P := by
  obtain ⟨e,proj,grid⟩ := split_grid π onto
  refine ⟨e,proj,?_,split_mass e grid⟩
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (grid x).mpr hx
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,(grid x).mp hy,rfl⟩
end Hollow.Marked
assert_kernel_only Hollow.Marked.peel
#print axioms Hollow.Marked.peel
assert_kernel_only Hollow.Marked.split_grid
#print axioms Hollow.Marked.split_grid
assert_kernel_only Hollow.Marked.split_projection
#print axioms Hollow.Marked.split_projection

namespace Hollow.Marked
open Diameter
variable {k d : ℕ}

/-- Center the mark while retaining exact identities for the base and for
every subsequently appended image. In particular, all corresponding
normalized volume inequalities transfer without a covolume factor. -/
theorem split_origin {P : Set (Space (k+d))} (p : Simplex.MaximalPoly 1 P)
    (π : Space (k+d) →ₗ[ℝ] Space k) (onto : π '' Diameter.Lattice (k+d) = Lattice k)
    {a : Space k} (lat : a ∈ Lattice k) :
    ∃ (e : Space (k+d) ≃ₗ[ℝ] (Space k × Space d)) (K S : Set (Space k × Space d)),
      (∀ x, (e x).1 = π x) ∧
      e '' Diameter.Lattice (k+d) = Lattice k ×ˢ Lattice d ∧
      K = (fun y => (a, (0:Space d)) + y) ⁻¹' (e '' P) ∧
      S.Finite ∧ (∀ y ∈ S, y.1 ∈ Lattice k ∧ y.2 ∈ Lattice d) ∧
      K = convexHull ℝ S ∧ (interior K).Nonempty ∧
      Disjoint (Lattice k ×ˢ Lattice d) (interior K) ∧
      volume.real K = volume.real P ∧
      Prod.fst '' K = (a + ·) ⁻¹' (π '' P) ∧
      ∀ {i : ℕ} (u : (Space k × Space d) →ₗ[ℝ] Space i),
        u '' K = (u (a,0) + ·) ⁻¹' ((u.comp e.toLinearMap) '' P) := by
  obtain ⟨e,proj,grid,mass⟩ := split_projection π onto
  let b : Space k × Space d := (a,0)
  let K := (b + ·) ⁻¹' (e '' P)
  let T := (AffineEquiv.constVAdd ℝ (Space k × Space d) (-b)).toAffineMap
  have image : T '' (e '' P) = K := by
    change (-b + ·) '' (e '' P) = K
    rw [image_add_left,neg_neg]
  have pull {i : ℕ} (u : (Space k × Space d) →ₗ[ℝ] Space i) :
      u '' K = (u (a,0) + ·) ⁻¹' ((u.comp e.toLinearMap) '' P) := by
    ext z
    constructor
    · rintro ⟨y,⟨x,hx,he⟩,rfl⟩
      exact ⟨x,hx,show u (e x) = u b + u y by rw [he,map_add]⟩
    rintro ⟨x,hx,he⟩
    change u (e x) = u b + z at he
    exact ⟨e x-b,⟨x,hx,by abel⟩,by rw [map_sub,he,add_sub_cancel_left]⟩
  obtain ⟨U,fu,lu,eq⟩ := p.1
  refine ⟨e,K,T '' (e '' U),proj,grid,rfl,(fu.image _).image _,?_,?_,?_,?_,?_,?_,pull⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have h : e x ∈ Lattice k ×ˢ Lattice d := by rw [← grid];exact mem_image_of_mem _ (lu hx)
    change -a + (e x).1 ∈ Lattice k ∧ -(0:Space d) + (e x).2 ∈ Lattice d
    rw [add_comm,←sub_eq_add_neg,neg_zero,zero_add]
    exact ⟨Simplex.lattice_sub h.1 lat,h.2⟩
  · rw [←T.image_convexHull]
    change K = T '' convexHull ℝ (e.toLinearMap '' U)
    rw [←e.toLinearMap.image_convexHull,eq]
    exact image.symm
  · obtain ⟨x,hx⟩ := p.2.1
    refine ⟨e x-b,preimage_interior_subset_interior_preimage
      (continuous_const.add continuous_id') ?_⟩
    have ie : e '' interior P = interior (e '' P) :=
      e.toContinuousLinearEquiv.toHomeomorph.image_interior _
    rw [←ie]
    exact ⟨x,hx,by change _ = b+(e x-b);abel⟩
  · apply disjoint_left.mpr
    rintro y ⟨hy,hz⟩ inside
    have iy : b + y ∈ interior (e '' P) :=
      (isOpenMap_add_left b).interior_preimage_subset_preimage_interior inside
    have ie : e '' interior P = interior (e '' P) :=
      e.toContinuousLinearEquiv.toHomeomorph.image_interior _
    rw [←ie] at iy
    obtain ⟨x,hx,ex⟩ := iy
    have lx : e x ∈ Lattice k ×ˢ Lattice d := by
      rw [ex]
      exact ⟨Simplex.lattice_add lat hy,show (0:Space d) + y.2 ∈ Lattice d by simpa⟩
    rw [← grid] at lx
    obtain ⟨w,hw,we⟩ := lx
    exact p.2.2.1 x (e.injective we ▸ hw) (by simpa)
  · unfold K
    rw [measureReal_def,Measure.volume_eq_prod,measure_preimage_add,←Measure.volume_eq_prod,
      mass,measureReal_def]
  · have up := pull (LinearMap.fst ℝ (Space k) (Space d))
    have eπ : (LinearMap.fst ℝ (Space k) (Space d)).comp e.toLinearMap = π :=
      LinearMap.ext proj
    rw [eπ] at up
    exact up
end Hollow.Marked
assert_kernel_only Hollow.Marked.split_origin
#print axioms Hollow.Marked.split_origin
