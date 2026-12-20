module

public import TetraStereo.HollowWeightEquality
public import TetraStereo.HollowInverse
public import TetraStereo.HollowProjection

@[expose] public section

/-!
# The base chart in the equality case

Subtracting the all-ones vector centers the standard Sylvester simplex.
The diagonal matrix of intercepts minus the all-ones matrix then carries
the contact basis coordinates to these centered coordinates. Its exact
integer inverse yields a unimodular affine chart back to the given base.
-/
noncomputable section
open Set
namespace Hollow.Marked
open Diameter
variable {k : ℕ} {v : Fin k → Space k} {y : Space k} {a : Fin k → ℕ}

def standardShift (k : ℕ) : Space k →ₗ[ℝ] Space k where
  toFun x i := (Shear.L 1 i.val:ℝ)*x i - ∑ j, x j
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]; ring
  map_smul' c x := by ext i; simp [←Finset.mul_sum];ring

theorem standardShift_grid (k : ℕ) :
    standardShift k '' Lattice k = Lattice k := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨fun i => Shear.L 1 i.val*z i - ∑ j, z j,?_⟩
    ext j
    simp [standardShift]
  rintro _ ⟨z,rfl⟩
  let t := fun i : ℕ => if h : i < k then z ⟨i,h⟩ else 0
  let w := Shear.back 1 k t
  refine ⟨fun i => (w i.val:ℝ),⟨fun i => w i.val,rfl⟩,?_⟩
  ext i
  have e := Shear.lin_back 1 i.isLt t
  change (Shear.L 1 i.val:ℤ) * w i.val - ↑(1:ℕ) * ∑ j ∈ Finset.range k, w j = t i.val at e
  rw [Nat.cast_one,one_mul,← Fin.sum_univ_eq_sum_range,show t i.val = z i from dite_eq_left i.isLt] at e
  change (Shear.L 1 i.val:ℝ) * (w i.val:ℝ) - ∑ j : Fin k, (w j.val:ℝ) = (z i:ℝ)
  exact_mod_cast e

theorem contact_grid (lv : ∀ i, v i ∈ Lattice k)
    (unit : |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1)
    (σ : Equiv.Perm (Fin k)) :
    Simplex.liftAlong (v ∘ σ) '' Lattice k = Lattice k := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    choose w hw using lv
    refine ⟨fun i => ∑ j, z j * w (σ j) i,?_⟩
    ext i
    simp [Simplex.liftAlong,←hw,Finset.sum_apply]
  intro x hx
  have lat : ∀ i, (Fin.cons (0:Space k) v : Fin (k+1) → Space k) i ∈ Lattice k := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨0,by ext; simp⟩
    | succ j => simpa using lv j
  obtain ⟨b,m,hm,h⟩ := integral_edge_relation _ lat x hx
  simp only [Fin.cons_succ,Fin.cons_zero,sub_zero] at h
  have mm : (m:ℝ)*m = 1 := by rw [←sq,←sq_abs,hm,unit,one_pow]
  let w := fun i => m*b i
  have rep : ∑ i, (w i:ℝ) • v i = x := by
    simp only [w,Int.cast_mul,mul_smul]
    rw [←Finset.smul_sum,h,smul_smul,mm,one_smul]
  exact ⟨fun i => (w (σ i):ℝ),⟨w ∘ σ,rfl⟩,
    (Equiv.sum_comp σ (fun i => (w i:ℝ) • v i)).trans rep⟩

theorem standardShift_apex (σ : Equiv.Perm (Fin k)) (tot : 1 + ∑ i, a i = f 1 k)
    (rigid : ∀ i, a (σ i) * (f 1 i.val + 1) = f 1 k) :
    standardShift k (fun i => (a (σ i):ℝ)) = 1 := by
  ext i
  change (Shear.L 1 i.val : ℝ)* a (σ i) - ∑ j, (a (σ j):ℝ) = 1
  have m : (Shear.L 1 i.val : ℝ)* a (σ i) = f 1 k := by
    rw [mul_comm]
    exact_mod_cast rigid i
  have t : 1 + ∑ j, (a j:ℝ) = f 1 k := by exact_mod_cast tot
  rw [m,Equiv.sum_comp σ (fun j => (a j:ℝ))]
  linarith

theorem standardShift_axis (i : Fin k) :
    standardShift k (Pi.single i 1) = -1 + Pi.single i (↑(f 1 i.val + 1 : ℕ) : ℝ) := by
  ext j
  by_cases e : j = i
  · subst j
    simp [standardShift,Pi.single_apply,Shear.L]
  simp [standardShift,Pi.single_apply,e]

theorem lattice_bijective (T : Space k →ₗ[ℝ] Space k)
    (onto : T '' Lattice k = Lattice k) : Function.Bijective T := by
  obtain ⟨g,hr,_⟩ := Simplex.split_lattice T onto
  have sur : Function.Surjective T := fun x => ⟨g x,hr x⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩

theorem base_map (lv : ∀ i, v i ∈ Lattice k)
    (unit : |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1)
    (rel : y + ∑ i, (a i:ℝ) • v i = 0) (tot : 1 + ∑ i, a i = f 1 k)
    (σ : Equiv.Perm (Fin k)) (rigid : ∀ i, a (σ i) * (f 1 i.val + 1) = f 1 k) :
    ∃ B : Space k →ᵃ[ℝ] Space k, B 0 = y ∧
      (∀ i, B (Pi.single i (↑(f 1 i.val + 1 : ℕ):ℝ)) = v (σ i)) ∧
      B '' Lattice k = Lattice k ∧ Function.Bijective B ∧ B 1 = 0 := by
  let M := standardShift k
  let C := Simplex.liftAlong (v ∘ σ)
  have cg := contact_grid lv unit σ
  have mg := standardShift_grid k
  obtain ⟨g,hr,lg⟩ := Simplex.split_lattice M mg
  have gm (x) : g (M x) = x := (lattice_bijective M mg).1 (hr (M x))
  let D := C.comp g
  let A := AffineEquiv.constVAdd ℝ (Space k) (-1)
  let B := D.toAffineMap.comp A.toAffineMap
  have ev (x) : B x = C (g (-1+x)) := rfl
  have lg' : g '' Lattice k = Lattice k := by
    apply Subset.antisymm lg.image_subset
    intro x hx
    exact ⟨M x,show M x ∈ Lattice k by rw [←mg];exact mem_image_of_mem _ hx,gm x⟩
  have ag : A '' Lattice k = Lattice k := by
    have one : (1 : Space k) ∈ Lattice k := ⟨1,by ext; simp⟩
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change -1 + x ∈ Lattice k
      rw [add_comm,←sub_eq_add_neg]
      exact Simplex.lattice_sub hx one
    intro x hx
    exact ⟨1+x,Simplex.lattice_add one hx,show -1+(1+x) = x by abel⟩
  refine ⟨B,?_,?_,?_,?_,by rw [ev,neg_add_cancel,map_zero,map_zero]⟩
  · have id : g 1 = fun i => (a (σ i):ℝ) := by
      rw [←standardShift_apex σ tot rigid]
      exact gm _
    rw [ev,add_zero,map_neg,id,map_neg]
    have cy : C (fun i => (a (σ i):ℝ)) = ∑ i, (a i:ℝ) • v i :=
      Equiv.sum_comp σ (fun i => (a i:ℝ) • v i)
    rw [cy]
    exact (eq_neg_of_add_eq_zero_left rel).symm
  · intro i
    rw [ev,←standardShift_axis,show g (standardShift k (Pi.single i 1)) = Pi.single i 1 from gm _]
    simp [C,Simplex.liftAlong,Pi.single_apply]
  · change (C ∘ g ∘ A) '' Lattice k = Lattice k
    rw [image_comp,image_comp,ag,lg']
    exact cg
  exact (lattice_bijective C cg).comp ((lattice_bijective g lg').comp A.bijective)

end Hollow.Marked
assert_kernel_only Hollow.Marked.standardShift_grid
#print axioms Hollow.Marked.standardShift_grid
assert_kernel_only Hollow.Marked.contact_grid
#print axioms Hollow.Marked.contact_grid
assert_kernel_only Hollow.Marked.standardShift_apex
#print axioms Hollow.Marked.standardShift_apex
assert_kernel_only Hollow.Marked.standardShift_axis
#print axioms Hollow.Marked.standardShift_axis
assert_kernel_only Hollow.Marked.lattice_bijective
#print axioms Hollow.Marked.lattice_bijective
assert_kernel_only Hollow.Marked.base_map
#print axioms Hollow.Marked.base_map
