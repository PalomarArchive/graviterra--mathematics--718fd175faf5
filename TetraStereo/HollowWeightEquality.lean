module

public import TetraStereo.HollowDenominator
public import TetraStereo.HollowBox
public import TetraStereo.HollowRoof
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! Positive barycentric tests imply the exact Sylvester weights for a
marked simplex. The vertices are allowed in arbitrary lattice coordinates.
The only geometric uniqueness input is that the marked height takes value
one at every interior lattice point. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k N : ℕ} {Q : Set (Space k)} {a : Fin k → ℕ} {v : Fin k → Space k}
  {y : Space k}

/-- A point passing the strict, cleared barycentric tests is interior.
A separating functional would have to be constant on the entire simplex. -/
theorem weight_interior (cv : Convex ℝ Q) (hi : (0:Space k) ∈ interior Q)
    (hy : y ∈ Q) (hv : ∀ i, v i ∈ Q)
    (rel : y + ∑ i, (a i:ℝ) • v i = 0) (tot : 1 + ∑ i, a i = N)
    (z : Fin k → ℤ) (t : ℤ) (eq : t = 1 - ∑ i, z i) (tp : 0 < t)
    (pos : ∀ i, 0 < (a i:ℤ)*t + (N:ℤ)*z i) :
    ∑ i, (z i:ℝ) • v i ∈ interior Q := by
  let x := ∑ i, (z i:ℝ) • v i
  by_contra bad
  obtain ⟨g,sep⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior bad
  have gp : 0 < g x := by simpa [x] using sep 0 hi
  have le (b) (hb : b ∈ Q) : g b ≤ g x := by
    have closed := closure_minimal (show interior Q ⊆ {u | g u ≤ g x}
      from fun u hu => (sep u hu).le) (isClosed_le g.continuous continuous_const)
    rw [cv.closure_interior_eq_closure_of_nonempty_interior ⟨_,hi⟩] at closed
    exact closed (subset_closure hb)
  have e₁ : ∑ i, (a i:ℝ) * g (v i) = -g y := by
    have e := congrArg g rel
    simp only [map_add,map_zero,map_sum,map_smul,smul_eq_mul] at e
    linarith
  have e₂ : ∑ i, (z i:ℝ) * g (v i) = g x := by simp [x]
  have e₃ : ∑ i, (a i:ℝ) = N-1 := by
    have : 1 + ∑ i, (a i:ℝ) = N := by exact_mod_cast tot
    linarith
  have e₄ : ∑ i, (z i:ℝ) = 1-t := by
    have : (t:ℝ) = 1 - ∑ i, (z i:ℝ) := by exact_mod_cast eq
    linarith
  let b := fun i => (t:ℝ)*a i + (N:ℝ)*z i
  have bp (i) : 0 < b i := by
    unfold b
    rw [mul_comm (t:ℝ)]
    exact_mod_cast pos i
  have h : ∑ i, b i * (g x - g (v i)) = (t:ℝ) * (g y - g x) := by
    unfold b
    simp_rw [mul_sub,add_mul,mul_assoc]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
      ←Finset.sum_mul,←Finset.sum_mul,e₁,e₂,e₃,e₄]
    ring
  have np := h.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (show (0:ℝ) ≤ t by exact_mod_cast tp.le) (sub_nonpos.mpr (le y hy)))
  have all (i) : g (v i) = g x := by
    have p := (Finset.single_le_sum (f := fun j => b j * (g x - g (v j)))
      (fun j _ => mul_nonneg (bp j).le (sub_nonneg.mpr (le _ (hv j))))
      (Finset.mem_univ i)).trans np
    exact le_antisymm (le _ (hv i))
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right p (bp i)))
  have zy : g y = g x := by
    simp only [all,sub_self,mul_zero,Finset.sum_const_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (by exact_mod_cast tp.ne' : (t:ℝ) ≠ 0))
  have nn : 0 ≤ ∑ i, (a i:ℝ) * g (v i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ((all i).symm ▸ gp.le)
  linarith

theorem weight_unique (cv : Convex ℝ Q) (hi : (0:Space k) ∈ interior Q)
    (hy : y ∈ Q) (hv : ∀ i, v i ∈ Q) (lv : ∀ i, v i ∈ Lattice k)
    (rel : y + ∑ i, (a i:ℝ) • v i = 0) (tot : 1 + ∑ i, a i = N)
    (c : Space k →ᵃ[ℝ] ℝ) (zero : ∀ i, c (v i) = 0)
    (one : ∀ x ∈ Lattice k, x ∈ interior Q → c x = 1)
    (z : Fin k → ℤ) (t : ℤ) (eq : t = 1 - ∑ i, z i) (tp : 0 < t)
    (pos : ∀ i, 0 < (a i:ℤ)*t + (N:ℤ)*z i) : ∀ i, z i = 0 := by
  let x := ∑ i, (z i:ℝ) • v i
  have lx : x ∈ Lattice k := by
    choose w hw using lv
    refine ⟨fun j => ∑ i, z i * w i j,?_⟩
    ext j
    simp [x,←hw,Finset.sum_apply]
  have c₀ := one 0 ⟨0,by ext; simp⟩ hi
  have cx : c x = 1 := one x lx (weight_interior cv hi hy hv rel tot z t eq tp pos)
  have lin (u : Space k) : c.linear u = c u - 1 := by
    have h : c.linear (u-0) = c u - c 0 := c.linear_apply_vsub u 0
    rwa [sub_zero,c₀] at h
  have sm : ∑ i, z i = 0 := by
    have r : c.linear x = 0 := by rw [lin,cx,sub_self]
    unfold x at r
    rw [map_sum] at r
    simp only [map_smul] at r
    simp only [lin,zero,smul_eq_mul,zero_sub,mul_neg,mul_one,
      Finset.sum_neg_distrib,neg_eq_zero] at r
    exact_mod_cast r
  have tt : t = 1 := by omega
  have n (i) : 0 ≤ z i := by
    have le : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have q := pos i
    rw [tt,mul_one] at q
    by_contra! bad
    have bound := mul_le_mul_of_nonneg_left (show z i ≤ -1 by omega) (Int.natCast_nonneg N)
    omega
  intro i
  exact le_antisymm (sm ▸ Finset.single_le_sum (f:=z) (fun j _ => n j)
    (Finset.mem_univ i)) (n i)

end Hollow.Marked
assert_kernel_only Hollow.Marked.weight_interior
#print axioms Hollow.Marked.weight_interior
assert_kernel_only Hollow.Marked.weight_unique
#print axioms Hollow.Marked.weight_unique

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {Q : Set (Space k)} {a : Fin k → ℕ} {v : Fin k → Space k}
  {y : Space k}

theorem weight_sorted (cv : Convex ℝ Q) (hi : (0:Space k) ∈ interior Q)
    (hy : y ∈ Q) (hv : ∀ i, v i ∈ Q) (lv : ∀ i, v i ∈ Lattice k)
    (rel : y + ∑ i, (a i:ℝ) • v i = 0) (tot : 1 + ∑ i, a i = f 1 k)
    (c : Space k →ᵃ[ℝ] ℝ) (zero : ∀ i, c (v i) = 0)
    (one : ∀ x ∈ Lattice k, x ∈ interior Q → c x = 1)
    (ap : ∀ i, 0 < a i) (ord : Antitone a) :
    ∀ i : Fin k, a i * (f 1 i.val + 1) = f 1 k := by
  let b := fun n : ℕ => if h : n < k then a ⟨n,h⟩ else 0
  have be (i : Fin k) : b i.val = a i := dite_eq_left i.isLt
  have bp : ∀ i < k, 0 < b i := fun i hi => (be ⟨i,hi⟩).symm ▸ ap ⟨i,hi⟩
  have bo : ∀ i, i+1 < k → b (i+1) ≤ b i := by
    intro i hl
    simp only [b,dite_eq_left hl,dite_eq_left (show i < k by omega)]
    exact ord (by exact Fin.mk_le_mk.mpr (by omega))
  have sum : 1 + ∑ i ∈ Finset.range k, b i = f 1 k := by
    rw [←Fin.sum_univ_eq_sum_range]
    simpa only [be]
  have un : Box.Unique 1 (f 1 k) b k := by
    intro z t tp pos
    have et : t = 1 - ∑ i : Fin k, z i.val := by
      unfold t
      rw [Nat.cast_one,one_mul,Fin.sum_univ_eq_sum_range]
    have p (i : Fin k) : 0 < (a i:ℤ)*t + (f 1 k:ℤ)*z i.val := by
      simpa only [Nat.cast_one,one_mul,be] using pos i i.isLt
    intro i il
    exact weight_unique cv hi hy hv lv rel tot c zero one (fun j => z j.val) t et tp p ⟨i,il⟩
  intro i
  simpa only [be] using
    (Box.rigidity zero_lt_one bp bo sum un).2 (one_mul _) i.val i.isLt

/-- Unsorted geometric version of the equality test. -/
theorem weight_rigidity (cv : Convex ℝ Q) (hi : (0:Space k) ∈ interior Q)
    (hy : y ∈ Q) (hv : ∀ i, v i ∈ Q) (lv : ∀ i, v i ∈ Lattice k)
    (rel : y + ∑ i, (a i:ℝ) • v i = 0) (tot : 1 + ∑ i, a i = f 1 k)
    (c : Space k →ᵃ[ℝ] ℝ) (zero : ∀ i, c (v i) = 0)
    (one : ∀ x ∈ Lattice k, x ∈ interior Q → c x = 1)
    (ap : ∀ i, 0 < a i) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, a (σ i) * (f 1 i.val + 1) = f 1 k := by
  let b := fun i => OrderDual.toDual (a i)
  let σ := Tuple.sort b
  have ord : Antitone (a ∘ σ) := Tuple.monotone_sort b
  refine ⟨σ,weight_sorted (v := v ∘ σ) (a := a ∘ σ) cv hi hy
    (fun i => hv _) (fun i => lv _) ?_ ?_ c (fun i => zero _) one (fun i => ap _) ord⟩
  · exact (congrArg (y + ·) (Equiv.sum_comp σ (fun i => (a i:ℝ) • v i))).trans rel
  exact (congrArg (1 + ·) (Equiv.sum_comp σ a)).trans tot
end Hollow.Marked
assert_kernel_only Hollow.Marked.weight_sorted
#print axioms Hollow.Marked.weight_sorted
assert_kernel_only Hollow.Marked.weight_rigidity
#print axioms Hollow.Marked.weight_rigidity

namespace Hollow.Marked
open Diameter
open scoped Matrix
variable {k : ℕ} {Q : Set (Space k)} {v : Fin k → Space k} {y : Space k}

/-- The integral apex has strictly negative coordinates in the contact basis. -/
theorem apex_coefficients (hi : (0:Space k) ∈ interior Q)
    (shape : Q = convexHull ℝ (insert y (range v)))
    (ly : y ∈ Lattice k) (lv : ∀ i, v i ∈ Lattice k)
    (unit : |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1) :
    ∃ a : Fin k → ℕ, (∀ i, 0 < a i) ∧ y + ∑ i, (a i:ℝ) • v i = 0 := by
  let M := edgeMatrix (Fin.cons (0:Space k) v)
  have mu : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (abs_pos.mp (show 0 < |M.det| by rw [show |M.det| = 1 from unit];exact one_pos))
  have lat : ∀ i, (Fin.cons (0:Space k) v : Fin (k+1) → Space k) i ∈ Lattice k := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨0,by ext; simp⟩
    | succ j => simpa using lv j
  obtain ⟨b,m,hm,h⟩ := integral_edge_relation _ lat y ly
  simp only [Fin.cons_succ,Fin.cons_zero,sub_zero] at h
  have mm : (m:ℝ)*m = 1 := by rw [←sq,←sq_abs,hm,unit,one_pow]
  let w := fun i => m * b i
  have rep : ∑ i, (w i:ℝ) • v i = y := by
    simp only [w,Int.cast_mul,mul_smul]
    rw [←Finset.smul_sum,h,smul_smul,mm,one_smul]
  let B := M⁻¹.mulVecLin
  have act (j : Fin k) : B (v j) = Pi.single j 1 := by
    have col : M *ᵥ Pi.single j 1 = v j := by
      rw [Matrix.mulVec_single_one]
      ext i
      simp [M,edgeMatrix]
    rw [←col,show B = M⁻¹.mulVecLin from rfl,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M mu,Matrix.one_mulVec]
  have neg (i : Fin k) : w i < 0 := by
    by_contra! z
    let g := (LinearMap.proj i).comp B
    have atv (j : Fin k) : g (v j) = if i = j then 1 else 0 := by
      change B (v j) i = _
      rw [act,Pi.single_apply]
    have yv : 0 ≤ g y := by
      rw [←rep,map_sum]
      simp [map_smul,atv,z]
    have nn : Q ⊆ {x | 0 ≤ g x} := by
      rw [shape]
      apply convexHull_min _ (convex_halfSpace_ge g.isLinear 0)
      refine insert_subset yv ?_
      rintro _ ⟨j,rfl⟩
      change 0 ≤ g (v j)
      rw [atv]
      split <;> norm_num
    have hm : (0:ℝ) • (-v i) ∈ interior Q := by simpa
    obtain ⟨r,hr,mem⟩ := (continuous_id.smul continuous_const :
      Continuous fun t : ℝ => t • (-v i)).tendsto 0 |>.eventually_mem
        (mem_interior_iff_mem_nhds.mp hm) |>.exists_gt
    have p : 0 ≤ g (r • (-v i)) := nn mem
    rw [map_smul,map_neg,atv,ite_eq_left rfl,smul_eq_mul] at p
    linarith
  let a := fun i => (-w i).toNat
  have ae (i) : (a i:ℝ) = -(w i:ℝ) := by
    rw [←Int.cast_natCast,show (a i:ℤ) = -w i from Int.toNat_of_nonneg (by have := neg i; omega),Int.cast_neg]
  refine ⟨a,fun i => by unfold a;have := neg i;omega,?_⟩
  simp only [ae,neg_smul,Finset.sum_neg_distrib,rep,add_neg_cancel]

theorem apex_rigidity (hi : (0:Space k) ∈ interior Q)
    (shape : Q = convexHull ℝ (insert y (range v)))
    (ly : y ∈ Lattice k) (lv : ∀ i, v i ∈ Lattice k)
    (unit : |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1)
    (c : Space k →ᵃ[ℝ] ℝ) (zero : ∀ i, c (v i) = 0)
    (one : ∀ x ∈ Lattice k, x ∈ interior Q → c x = 1)
    (top : c y = f 1 k) :
    ∃ a : Fin k → ℕ, (∀ i, 0 < a i) ∧ y + ∑ i, (a i:ℝ) • v i = 0 ∧
      1 + ∑ i, a i = f 1 k ∧
      ∃ σ : Equiv.Perm (Fin k), ∀ i, a (σ i) * (f 1 i.val + 1) = f 1 k := by
  obtain ⟨a,ap,rel⟩ := apex_coefficients hi shape ly lv unit
  have c₀ := one 0 ⟨0,by ext; simp⟩ hi
  have lin (u : Space k) : c.linear u = c u - 1 := by
    have h : c.linear (u-0) = c u - c 0 := c.linear_apply_vsub u 0
    rwa [sub_zero,c₀] at h
  have aux := congrArg c.linear rel
  simp only [map_add,map_zero,map_sum,map_smul] at aux
  simp only [lin,zero,top,smul_eq_mul,zero_sub,mul_neg,mul_one,Finset.sum_neg_distrib] at aux
  have tot : 1 + ∑ i, a i = f 1 k := by
    exact_mod_cast (show 1 + ∑ i, (a i:ℝ) = f 1 k by linarith)
  have sub : insert y (range v) ⊆ Q := by rw [shape]; exact subset_convexHull ℝ _
  have cv : Convex ℝ Q := by rw [shape];exact convex_convexHull ℝ _
  exact ⟨a,ap,rel,tot,weight_rigidity cv hi (sub (mem_insert _ _))
    (fun i => sub (mem_insert_of_mem _ (mem_range_self i))) lv rel tot c zero one ap⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.apex_coefficients
#print axioms Hollow.Marked.apex_coefficients
assert_kernel_only Hollow.Marked.apex_rigidity
#print axioms Hollow.Marked.apex_rigidity
