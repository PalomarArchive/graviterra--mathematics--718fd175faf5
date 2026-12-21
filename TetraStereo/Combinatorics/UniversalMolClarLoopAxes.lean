module

public import TetraStereo.Combinatorics.UniversalMolClarLoopParity

@[expose] public section

/-! # Common-axis data, two-spin correlations and the Y parity rule -/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] {r s : ℕ}
  {A : Ens (Spin J) r} {B : Ens (Spin J) s} {w : Word J}

def toZ (w : Word J) : Word J := fun j => if w j = one then one else Z

theorem Invariant.axis (h : Invariant A) (a : Letter) (hw : ∀ j, w j = one ∨ w j = a)
    (ax : a = X ∨ a = Y) : read A (matrix (toZ w)) = read A (matrix w) := by
  obtain ⟨M,m,o,e⟩ := rotations a ax
  conv_lhs => rw [← h M m,compress,power,matrix,pull_tens]
  rw [matrix]
  congr 2
  funext j
  by_cases n : w j = one
  · simp [toZ,n,o.2,show scaled 1 (eye : Obs Bool) = eye by funext x y;simp [scaled]]
  · simp only [Function.comp_apply,toZ,ite_eq_right n,e]
    rw [(hw j).resolve_left n]

theorem from_same (ha : Invariant A) (hb : Invariant B)
    (z : SameZ A B) (a : Letter) (hw : ∀ j, w j = one ∨ w j = a) :
    read A (matrix w) = read B (matrix w) := by
  by_cases h : a = X ∨ a = Y
  · rw [← ha.axis a hw h,← hb.axis a hw h]
    apply z.agree (diagonal_matrix _)
    intro j
    unfold toZ
    split <;> simp
  · apply z.agree (diagonal_matrix _)
    have e : a = one ∨ a = Z := by cases a <;> simp_all
    intro j
    exact (hw j).elim (fun s => .inl s) (fun s => s.symm ▸ e)

theorem even_readings (ha : Invariant A) (hb : Invariant B)
    (z : SameZ A B) (small : weight w ≤ 3)
    (ok : weight w ≤ 2 ∨ ∀ j, w j ≠ Y) :
    read A (matrix w) = read B (matrix w) := by
  rcases classify w small with ⟨a,hw⟩|⟨e,_,k,_⟩|⟨_,n,b⟩
  · exact from_same ha hb z a hw
  · rcases ok with t|t
    · omega
    · have f : occurs Y w = 0 := by simp [occurs,t]
      omega
  · rw [ha.cancel n b,hb.cancel n b]

omit [DecidableEq J] in
theorem matrix_conj (w : Word J) (x y : Spin J) :
    conj (matrix w x y) = (-1:ℂ) ^ occurs Y w * matrix w x y := by
  have e (j) : conj (pauli (w j) (x j) (y j)) =
      (if w j = Y then (-1:ℂ) else 1) * pauli (w j) (x j) (y j) := by
    cases w j <;> cases x j <;> cases y j <;> simp [pauli,entry,sign]
  rw [matrix,tens,map_prod,occurs,← prod_const,prod_filter,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => e j

def symmetricDifference {H : Type*} (A : Ens H r) (B : Ens H s) :=
  ∀ x y, gram A x y - gram B x y = gram A y x - gram B y x

theorem odd_readings (h : symmetricDifference A B) (n : occurs Y w = 1) :
    read A (matrix w) = read B (matrix w) := by
  let d (x y : Spin J) := (gram A x y - gram B x y) * matrix w x y
  have antisym (x y : Spin J) : d x y = -d y x := by
    have e : matrix w x y = -matrix w y x := by rw [← hermitian,matrix_conj,n];ring
    unfold d
    rw [h x y,e]
    exact mul_neg _ _
  have eq : (∑ x, ∑ y, d x y) = -(∑ x, ∑ y, d x y) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => antisym y x
  have zero : (∑ x, ∑ y, d x y) = 0 := by linear_combination eq / 2
  apply sub_eq_zero.mp
  simp only [read,pair,← sum_sub_distrib,← sub_mul]
  exact zero

theorem three_readings (ha : Invariant A) (hb : Invariant B)
    (z : SameZ A B) (h : symmetricDifference A B) (small : weight w ≤ 3) :
    read A (matrix w) = read B (matrix w) := by
  rcases classify w small with ⟨a,hw⟩|⟨_,_,k,_⟩|⟨_,n,b⟩
  · exact from_same ha hb z a hw
  · exact odd_readings h k
  · rw [ha.cancel n b,hb.cancel n b]

assert_kernel_only even_readings
assert_kernel_only matrix_conj
assert_kernel_only three_readings
end
end TetraStereo.Clar.Quantum
