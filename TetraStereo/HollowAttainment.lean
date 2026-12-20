module

public import TetraStereo.HollowWalls
public import TetraStereo.HollowShear
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Maximality and exact volume of the coordinate examples in all dimensions. -/
noncomputable section
namespace Hollow.Simplex
open Set MeasureTheory
variable {n u : ℕ}

def lattice (n : ℕ) : Set (Vec n) := range fun z : Fin n → ℤ => fun i => (z i : ℝ)

def LatticePolytope (P : Set (Vec n)) : Prop :=
  ∃ S : Set (Vec n), S.Finite ∧ S ⊆ lattice n ∧ convexHull ℝ S = P

def Avoids (u : ℕ) (P : Set (Vec n)) : Prop :=
  ∀ z ∈ lattice n, (u : ℝ) • z ∉ interior P

def MaximalPoly (u : ℕ) (P : Set (Vec n)) : Prop :=
  LatticePolytope P ∧ (interior P).Nonempty ∧ Avoids u P ∧
  ∀ K, LatticePolytope K → Avoids u K → P ⊆ K → K = P

def slack (L : Vec n) : Option (Fin n) → Vec n → ℝ
  | none => fun x => 1 - gauge L x
  | some i => fun x => x i

theorem slack_eq (L : Vec n) : walls (slack L) = region L 1 := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => h (some i), sub_nonneg.mp (h none)⟩
  · intro h i
    cases i with
    | none => exact sub_nonneg.mpr h.2
    | some i => exact h.1 i

theorem slack_cont (L : Vec n) (i : Option (Fin n)) : Continuous (slack L i) := by
  cases i with
  | none => exact continuous_const.sub (continuous_gauge L)
  | some i => exact continuous_apply i

theorem slack_linear (L : Vec n) : LinearOnRays (slack L) := by
  intro i w x t
  cases i with
  | some i => rfl
  | none =>
    simp only [slack, gauge, ray, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_div, mul_div_assoc, sub_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring

def vertex (L : Vec n) : Option (Fin n) → Vec n
  | none => 0
  | some i => fun j => if i = j then L i else 0

theorem hull (L : Vec n) (p : ∀ i, 0 < L i) :
    convexHull ℝ (range (vertex L)) = region L 1 := by
  refine Subset.antisymm (convexHull_min ?_ (convex_region L 1)) ?_
  · rintro _ ⟨i,rfl⟩
    cases i with
    | none => simp [vertex,region,gauge]
    | some i =>
      constructor
      · intro j
        simp only [vertex]
        split
        · exact (p i).le
        · exact le_rfl
      · simp [gauge,vertex,ite_div,(p i).ne']
  intro x hx
  let w : Option (Fin n) → ℝ
    | none => 1 - gauge L x
    | some i => x i / L i
  have wn : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    cases i with
    | none => exact sub_nonneg.mpr hx.2
    | some i => exact div_nonneg (hx.1 i) (p i).le
  have wt : ∑ i, w i = 1 := by simp [Fintype.sum_option,w,gauge]
  have comb := (convex_convexHull ℝ (range (vertex L))).sum_mem wn wt
    (fun i _ => subset_convexHull ℝ _ (mem_range_self (f := vertex L) i))
  have e : ∑ i, w i • vertex L i = x := by
    ext j
    simp [Fintype.sum_option,Finset.sum_apply,w,vertex,mul_ite,(p j).ne']
  rwa [e] at comb

theorem poly {L : Vec n} (p : ∀ i, 0 < L i) (z : ∀ i, ∃ k : ℤ, L i = k) :
    LatticePolytope (region L 1) := by
  refine ⟨_, finite_range (vertex L),?_,hull L p⟩
  rintro _ ⟨i,rfl⟩
  cases i with
  | none => exact ⟨0,by ext; simp [vertex]⟩
  | some i =>
    obtain ⟨k,hk⟩ := z i
    refine ⟨fun j => if i = j then k else 0, ?_⟩
    ext j
    simp [vertex,hk]

def witness (u : ℕ) (i : Option (Fin n)) : Vec n :=
  fun j => if i = some j then 0 else u

theorem witness_lattice (u : ℕ) (i : Option (Fin n)) :
    ∃ z ∈ lattice n, (u : ℝ) • z = witness u i := by
  let v : Fin n → ℤ := fun j => if i = some j then 0 else 1
  refine ⟨fun j => ↑(v j),⟨v,rfl⟩,?_⟩
  ext j
  simp [v,witness,mul_ite]

section
variable {L : Vec n} (p : ∀ i, 0 < L i) (hu : 0 < u)
    (unit : ∑ i, (u : ℝ) / L i = 1)

include unit in
theorem witness_on (i : Option (Fin n)) : slack L i (witness u i) = 0 := by
  cases i with
  | none => simp [witness,slack,gauge,unit]
  | some i => simp [witness,slack]

include p hu unit in
theorem witness_other (i j : Option (Fin n)) (hne : j ≠ i) :
    0 < slack L j (witness u i) := by
  have h : (0 : ℝ) < u := by exact_mod_cast hu
  cases j with
  | some j => simpa [slack,witness,Ne.symm hne] using h
  | none =>
    obtain ⟨i,rfl⟩ := Option.ne_none_iff_exists'.mp (Ne.symm hne)
    apply sub_pos.mpr
    rw [← unit]
    apply Finset.sum_lt_sum
    · intro j _
      apply div_le_div_of_nonneg_right _ (p j).le
      unfold witness
      split <;> linarith
    · exact ⟨i,Finset.mem_univ _,div_lt_div_of_pos_right (by simp [witness,h]) (p i)⟩

include hu unit in
theorem center : ∀ i, 0 < slack L i (fun _ => (u : ℝ)/2) := by
  intro i
  cases i with
  | some i => change 0 < (u : ℝ)/2; positivity
  | none =>
    have e : gauge L (fun _ => (u : ℝ)/2) = (∑ i, (u : ℝ) / L i) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => div_right_comm _ _ _
    simp [slack,e,unit]
    norm_num

include p hu unit in
theorem avoids : Avoids u (region L 1) := by
  rw [← slack_eq]
  rintro _ ⟨z,rfl⟩ hi
  have pos := strict_walls (slack_linear L) (center hu unit) hi
  have sub : 0 < 1 - gauge L ((u : ℝ) • (fun i => (z i : ℝ))) := pos none
  apply (not_le_of_gt (sub_pos.mp sub))
  rw [← unit]
  apply Finset.sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (p i).le
  have hp : 0 < (u : ℝ) * z i := pos (some i)
  have hz : (0 : ℝ) < z i := pos_of_mul_pos_right hp (by positivity)
  have hz' : 0 < z i := by exact_mod_cast hz
  exact le_mul_of_one_le_right (by positivity) (by change (1 : ℝ) ≤ (z i : ℝ); exact_mod_cast (show (1 : ℤ) ≤ z i by omega))

include p hu unit in
theorem strongly_maximal {K : Set (Vec n)} (hc : Convex ℝ K) (empty : Avoids u K)
    (sub : region L 1 ⊆ K) : K = region L 1 := by
  refine Subset.antisymm ?_ sub
  rw [← slack_eq] at sub ⊢
  intro x hx i
  by_contra! h
  obtain ⟨z,hz,he⟩ := witness_lattice u i
  apply empty z hz
  rw [he]
  exact beyond (slack_cont L) (slack_linear L) hc sub (witness_on unit i)
    (witness_other p hu unit i) hx h

include p hu unit in
theorem maximal (z : ∀ i, ∃ k : ℤ, L i = k) : MaximalPoly u (region L 1) := by
  refine ⟨poly p z,?_,avoids p hu unit,?_⟩
  · rw [← slack_eq]
    exact ⟨_,wall_interior (slack_cont L) (center hu unit)⟩
  · rintro K ⟨S,_,_,rfl⟩
    exact strongly_maximal p hu unit (convex_convexHull ℝ S)
end

end Hollow.Simplex

assert_kernel_only Hollow.Simplex.hull
assert_kernel_only Hollow.Simplex.avoids
assert_kernel_only Hollow.Simplex.strongly_maximal
assert_kernel_only Hollow.Simplex.maximal
#print axioms Hollow.Simplex.maximal

namespace Hollow.Simplex
open Set MeasureTheory
variable {n u : ℕ}

/-- Dimension n+1, with the longest intercept listed first. -/
def axes (u n : ℕ) : Vec (n+1) :=
  Fin.cons (f u n : ℝ) (fun i : Fin n => (Shear.L u i : ℝ))

def exampleBody (u n : ℕ) := region (axes u n) 1

theorem f_positive (hu : 0 < u) (n : ℕ) : 0 < f u n := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [f]; positivity

theorem axes_pos (hu : 0 < u) (n : ℕ) : ∀ i, 0 < axes u n i := by
  rw [Fin.forall_fin_succ]
  simp only [axes,Fin.cons_zero,Fin.cons_succ,Shear.L]
  exact ⟨by exact_mod_cast f_positive hu n, fun _ => by positivity⟩

theorem axes_int (u n : ℕ) : ∀ i, ∃ k : ℤ, axes u n i = k := by
  rw [Fin.forall_fin_succ]
  simp only [axes,Fin.cons_zero,Fin.cons_succ]
  exact ⟨⟨f u n,by simp⟩,fun i => ⟨Shear.L u i, by simp⟩⟩

theorem axes_unit (hu : 0 < u) (n : ℕ) : ∑ i, (u : ℝ) / axes u n i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [axes,Fin.cons_zero,Fin.cons_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j => (u : ℝ) / Shear.L u j)]
  induction n with
  | zero => simp [f,hu.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, f,Shear.L]
    push_cast
    have h : (0 : ℝ) < f u n := by exact_mod_cast f_positive hu n
    field_simp
    ring

theorem axes_prod (hu : 0 < u) (n : ℕ) :
    ∏ i, axes u n i = (f u n : ℝ)^2 / u := by
  rw [Fin.prod_univ_succ]
  simp only [axes,Fin.cons_zero,Fin.cons_succ]
  rw [Fin.prod_univ_eq_prod_range (fun j => (Shear.L u j : ℝ))]
  have h : ∏ i ∈ Finset.range n, (Shear.L u i : ℝ) = (Shear.H u n : ℝ) := by
    simp [Shear.H]
  rw [h,Shear.prod_identity]
  push_cast
  field_simp

theorem attainment (hu : 0 < u) (n : ℕ) :
    MaximalPoly u (exampleBody u n) ∧
    (∀ K, Convex ℝ K → Avoids u K → exampleBody u n ⊆ K → K = exampleBody u n) ∧
    volume (exampleBody u n) =
      ENNReal.ofReal ((f u n : ℝ)^2 / u / (n+1).factorial) := by
  refine ⟨maximal (axes_pos hu n) hu (axes_unit hu n) (axes_int u n),
    fun K => strongly_maximal (axes_pos hu n) hu (axes_unit hu n),?_⟩
  rw [exampleBody,volume_region _ (axes_pos hu n) _ zero_le_one,axes_prod hu,one_pow,one_mul]

theorem averkov_example (n : ℕ) :
    MaximalPoly 1 (exampleBody 1 n) ∧
    (n+1).factorial * (volume (exampleBody 1 n)).toReal = (f 1 n : ℝ)^2 := by
  obtain ⟨h,_,v⟩ := attainment (u := 1) (by decide) n
  refine ⟨h,?_⟩
  rw [v,Nat.cast_one,div_one,ENNReal.toReal_ofReal (by positivity)]
  field_simp

end Hollow.Simplex

assert_kernel_only Hollow.Simplex.axes_unit
assert_kernel_only Hollow.Simplex.axes_prod
assert_kernel_only Hollow.Simplex.attainment
assert_kernel_only Hollow.Simplex.averkov_example
#print axioms Hollow.Simplex.attainment
