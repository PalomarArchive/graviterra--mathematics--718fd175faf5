module

public import TetraStereo.HollowDiameterAdapt
public import TetraStereo.HollowSimplex
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! Splitting off a longest lattice chord. The first coordinate becomes
the vertical fibre, and the other coordinates form the base. -/

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Hollow.Diameter

variable {n : ℕ} {K : Set (Space (n+1))} {e : Auto (n+1)}
  {B : Set (Space n × ℝ)} {L : ℝ}

def join (n : ℕ) : (Space n × ℝ) ≃ₗ[ℝ] Space (n+1) where
  toFun x := Simplex.split n (x.2,x.1)
  invFun y := ((Simplex.split n).symm y).swap
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp [Simplex.split_zero,Simplex.split_succ]
  map_smul' r x := by
    ext i
    cases i using Fin.cases <;> simp [Simplex.split_zero,Simplex.split_succ]

def adapted (e : Auto (n+1)) := e.trans (join n).symm

theorem join_zero (x : Space n × ℝ) : join n x 0 = x.2 :=
  Simplex.split_zero _ _

theorem join_succ (x : Space n × ℝ) (i : Fin n) : join n x i.succ = x.1 i :=
  Simplex.split_succ _ _ _

theorem join_grid (x : Space n × ℝ) :
    join n x ∈ Lattice (n+1) ↔ x ∈ Chord.grid (Lattice n) := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨⟨fun i => z i.succ,?_⟩,z 0,?_⟩
    · exact funext fun i => (congrFun hz i.succ).trans (join_succ x i)
    · exact ((congrFun hz 0).trans (join_zero x)).symm
  · rintro ⟨⟨w,hw⟩,k,hk⟩
    refine ⟨Fin.cons k w,?_⟩
    ext i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero,join_zero] using hk.symm
    | succ i => simpa only [Fin.cons_succ,join_succ] using congrFun hw i

theorem adapted_grid (he : Integral e) (x : Space (n+1)) :
    adapted e x ∈ Chord.grid (Lattice n) ↔ x ∈ Lattice (n+1) := by
  rw [← join_grid]
  simpa [adapted] using he x

theorem adapted_mem (e : Auto (n+1)) (K : Set (Space (n+1))) (x : Space n × ℝ) :
    x ∈ adapted e '' K ↔ join n x ∈ e '' K := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,by simp [adapted]⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,by simp [adapted,h]⟩

theorem adapted_mass (he : Integral e) (K : Set (Space (n+1))) :
    volume (adapted e '' K) = volume K := by
  have eq : adapted e '' K = (MeasurableEquiv.prodComm : (Space n × ℝ) ≃ᵐ (ℝ × Space n)) ⁻¹'
      (Simplex.split n ⁻¹' (e '' K)) := by
    ext x
    exact adapted_mem e K x
  have p : MeasurePreserving (MeasurableEquiv.prodComm : (Space n × ℝ) ≃ᵐ (ℝ × Space n)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  rw [eq,p.measure_preimage_equiv,(Simplex.split_preserves n).measure_preimage_equiv,he.mass]

theorem adapted_interior (e : Auto (n+1)) (K : Set (Space (n+1))) :
    adapted e '' interior K = interior (adapted e '' K) :=
  (adapted e).toContinuousLinearEquiv.toHomeomorph.image_interior K

theorem adapted_bound (he : Integral e) (b : Bound K L) :
    ∀ v ∈ Chord.grid (Lattice n), v ≠ 0 → ∀ r : ℝ,
      r • v ∈ adapted e '' K - adapted e '' K → r ≤ L := by
  rintro v hv nz r ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,eq⟩
  have hv' : (adapted e).symm v ∈ Lattice (n+1) := by
    rwa [← adapted_grid he,LinearEquiv.apply_symm_apply]
  refine b _ hv' (by simpa) r ⟨x,hx,y,hy,?_⟩
  apply (adapted e).injective
  rwa [map_sub,map_smul,LinearEquiv.apply_symm_apply]

structure Split (K : Set (Space (n+1))) (e : Auto (n+1)) (L : ℝ)
    (B : Set (Space n × ℝ)) : Prop where
  integral : Integral e
  pos : 0 < L
  bound : Bound K L
  mem : ∀ x, x ∈ B ↔ Simplex.split n (x.2,x.1) ∈ e '' K
  image : B = adapted e '' K
  compact : IsCompact B
  convex : Convex ℝ B
  full : (interior B).Nonempty
  hollow : Disjoint (Chord.grid (Lattice n)) (interior B)
  mass : volume B = volume K
  attained : (Chord.level B L).Nonempty
  hmax : ∀ t, (Chord.level B t).Nonempty → t ≤ L
  lift : ∀ v ∈ Lattice n, v ≠ 0 → Chord.liftBound B v L

theorem split (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice (n+1)) (interior K)) :
    ∃ (e : Auto (n+1)) (L : ℝ) (B : Set (Space n × ℝ)), Split K e L B := by
  obtain ⟨l,hl,b,v,hv,⟨x,hx,y,hy,eq⟩⟩ := peak (by omega) hk full
  obtain ⟨f,hf,hz⟩ := adapt hv 0
  let a := adapted f
  have av : a v = (0,1) := by
    apply (join n).injective
    rw [show join n (a v) = f v by simp [a,adapted],hz]
    ext i
    cases i using Fin.cases <;> simp [join_zero,join_succ]
  refine ⟨f,l,a '' K,hf,hl,b,adapted_mem f K,rfl,
    hk.image a.toContinuousLinearEquiv.continuous, cv.linear_image a.toLinearMap,
    ?_,?_,adapted_mass hf K,?_,?_,?_⟩
  · rw [← adapted_interior]
    exact full.image _
  · rw [← adapted_interior]
    apply disjoint_left.mpr
    rintro _ lat ⟨p,hp,rfl⟩
    exact disjoint_left.mp hol ((adapted_grid hf p).mp lat) hp
  · change x-y = l • v at eq
    have ez : a x - a y = (0,l) := by rw [← map_sub,eq,map_smul,av];simp
    refine ⟨(a y).1,(a y).2,mem_image_of_mem _ hy,x,hx,?_⟩
    rw [sub_eq_iff_eq_add.mp ez]
    exact Prod.ext (zero_add _) (add_comm _ _)
  · rintro t ⟨u,r,lo,hi⟩
    refine adapted_bound hf b (0,1) ⟨⟨0,by ext; simp⟩,1,by simp⟩ (by simp) t ?_
    refine ⟨_,hi,_,lo,?_⟩
    ext <;> simp
  · intro w hw nw k r hr
    exact adapted_bound hf b (w,k) ⟨hw,k,rfl⟩
      (fun h => nw (congrArg Prod.fst h)) r hr

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.join_grid
assert_kernel_only Hollow.Diameter.adapted_grid
assert_kernel_only Hollow.Diameter.adapted_mem
assert_kernel_only Hollow.Diameter.adapted_mass
assert_kernel_only Hollow.Diameter.adapted_interior
assert_kernel_only Hollow.Diameter.adapted_bound
assert_kernel_only Hollow.Diameter.split
#print axioms Hollow.Diameter.split

namespace Hollow.Diameter
variable {n : ℕ} {K : Set (Space (n+1))} {e : Auto (n+1)}
  {B : Set (Space n × ℝ)} {L : ℝ}

theorem adapted_lattice (he : Integral e) :
    adapted e '' Lattice (n+1) = Chord.grid (Lattice n) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (adapted_grid he x).mpr hx
  · intro x hx
    refine ⟨(adapted e).symm x,(adapted_grid he _).mp ?_,LinearEquiv.apply_symm_apply _ _⟩
    rwa [LinearEquiv.apply_symm_apply]

/-- Pullbacks preserve the entire image and the image lattice, including
the one-dimensional case of integral widths. -/
theorem Split.pull (h : Split K e L B) {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : (Space n × ℝ) →ₗ[ℝ] F) :
    ∃ g : Space (n+1) →ₗ[ℝ] F, g '' K = f '' B ∧
      g '' Lattice (n+1) = f '' Chord.grid (Lattice n) := by
  refine ⟨f.comp (adapted e).toLinearMap,?_,?_⟩
  · rw [h.image,image_image]
    rfl
  · rw [← adapted_lattice h.integral,image_image]
    rfl

theorem Split.projection (h : Split K e L B) :
    ∃ g : Space (n+1) →ₗ[ℝ] Space n, g '' K = Prod.fst '' B ∧
      g '' Lattice (n+1) = Lattice n := by
  obtain ⟨g,a,c⟩ := h.pull (LinearMap.fst ℝ (Space n) ℝ)
  refine ⟨g,a,c.trans ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.1
  · exact fun x hx => ⟨(x,0),⟨hx,0,by simp⟩,rfl⟩

theorem Split.radius (h : Split K e L B) :
    Chord.radius (Chord.grid (Lattice n)) B = Chord.radius (Lattice (n+1)) K := by
  rw [h.image]
  unfold Chord.radius
  congr 1
  ext s
  let a := adapted e
  refine ⟨fun h' => ⟨h'.1,fun z => ?_⟩,fun h' => ⟨h'.1,fun z => ?_⟩⟩
  · obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := h'.2 (a z)
    exact ⟨x,hx,(adapted_grid h.integral _).mp (by rwa [map_add,map_smul])⟩
  · obtain ⟨x,hx,mem⟩ := h'.2 (a.symm z)
    have m := (adapted_grid h.integral _).mpr mem
    change a (a.symm z + s • x) ∈ _ at m
    rw [map_add,map_smul,LinearEquiv.apply_symm_apply] at m
    exact ⟨_,⟨x,hx,rfl⟩,m⟩

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.join_zero
assert_kernel_only Hollow.Diameter.join_succ
assert_kernel_only Hollow.Diameter.adapted_lattice
assert_kernel_only Hollow.Diameter.Split.pull
assert_kernel_only Hollow.Diameter.Split.projection
assert_kernel_only Hollow.Diameter.Split.radius
#print axioms Hollow.Diameter.Split.pull
#print axioms Hollow.Diameter.Split.projection
#print axioms Hollow.Diameter.Split.radius
