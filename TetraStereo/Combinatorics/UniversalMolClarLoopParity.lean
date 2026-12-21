module

public import TetraStereo.Combinatorics.UniversalMolClarLoopStates

@[expose] public section

/-! # Pauli selection rules on a singlet

A half turn around an axis negates exactly the other two
Pauli letters. Up to degree three, a nonzero moment is therefore
a common-axis test or contains exactly one X, one Y and one Z.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] {r s : ℕ}

def Invariant (A : Ens (Spin J) r) :=
  ∀ U : Obs Bool, det U = 1 → encode (power J U) A = A

def half (a : Letter) : Obs Bool := scaled Complex.I (pauli a)
def factor (a b : Letter) : ℂ := if b ≠ one ∧ b ≠ a then -1 else 1

theorem half_det (a : Letter) (ha : a ≠ one) : det (half a) = 1 := by
  cases a <;> norm_num [det,half,scaled,pauli,entry,sign,Complex.I_mul_I] at *

theorem half_pull (a b : Letter) (ha : a ≠ one) :
    pull (half a) (pauli b) = scaled (factor a b) (pauli b) := by
  funext x y
  cases a <;> try contradiction
  all_goals cases b <;> cases x <;> cases y <;>
    norm_num [pull,form,half,scaled,pauli,factor,entry,sign,Complex.I_mul_I]

def occurs (a : Letter) (w : Word J) := (univ.filter fun j => w j = a).card
def other (a : Letter) (w : Word J) := (univ.filter fun j => w j ≠ one ∧ w j ≠ a).card

omit [DecidableEq J] in
theorem factor_product (a : Letter) (w : Word J) :
    (∏ j, factor a (w j)) = (-1:ℂ) ^ other a w := by
  rw [other,← prod_const,prod_filter]
  rfl

omit [DecidableEq J] in
theorem split_weight {a : Letter} (ha : a ≠ one) (w : Word J) :
    other a w + occurs a w = weight w := by
  simp only [weight,other,occurs,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases a <;> cases w j <;> simp_all

omit [DecidableEq J] in
theorem partition_weight (w : Word J) : occurs X w + occurs Y w + occurs Z w = weight w := by
  simp only [weight,occurs,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases w j <;> decide

omit [DecidableEq J] in
theorem common_of_other {a : Letter} {w : Word J} (n : other a w = 0) :
    ∀ j, w j = one ∨ w j = a := by
  intro j
  have empty := card_eq_zero.mp n
  by_contra! h
  have mem : j ∈ univ.filter (fun k => w k ≠ one ∧ w k ≠ a) := mem_filter.mpr ⟨mem_univ j,h⟩
  rw [empty] at mem
  exact notMem_empty j mem

variable {A : Ens (Spin J) r} {B : Ens (Spin J) s}

theorem Invariant.cancel (h : Invariant A) {w : Word J} {a : Letter} (ha : a ≠ one)
    (odd : other a w = 1 ∨ other a w = 3) : read A (matrix w) = 0 := by
  have e : read A (matrix w) = read A (pull (power J (half a)) (matrix w)) := by
    rw [← compress,h _ (half_det _ ha)]
  conv_rhs at e =>
    rw [power,matrix,pull_tens]
    simp only [Function.comp_apply,half_pull a _ ha]
    rw [tens_scaled (fun i => pauli (w i)) (fun j => factor a (w j)),factor_product,read,pair_scaled]
  change read A (matrix w) = (-1:ℂ) ^ other a w * read A (matrix w) at e
  have f : (-1:ℂ) ^ other a w = -1 := by rcases odd with i|i <;> norm_num [i]
  rw [f] at e
  linear_combination e / 2

omit [DecidableEq J] in
theorem classify (w : Word J) (small : weight w ≤ 3) :
    (∃ a, ∀ j, w j = one ∨ w j = a) ∨
    (weight w = 3 ∧ occurs X w = 1 ∧ occurs Y w = 1 ∧ occurs Z w = 1) ∨
    (∃ a, a ≠ one ∧ (other a w = 1 ∨ other a w = 3)) := by
  by_cases exotic : ∃ a, a ≠ one ∧ (other a w = 1 ∨ other a w = 3)
  · exact .inr (.inr exotic)
  by_cases e : ∃ a, other a w = 0
  · obtain ⟨a,h⟩ := e
    exact .inl ⟨a,common_of_other h⟩
  have two (a : Letter) (h : a ≠ one) : other a w = 2 := by
    have k := split_weight h w
    have n : ¬(other a w = 1 ∨ other a w = 3) := fun f => exotic ⟨a,h,f⟩
    have z : other a w ≠ 0 := fun g => e ⟨a,g⟩
    omega
  have one_each (a : Letter) (h : a ≠ one) : 2 + occurs a w = weight w := by
    rw [← two a h,split_weight h]
  have x := one_each X (by decide)
  have y := one_each Y (by decide)
  have z := one_each Z (by decide)
  have all := partition_weight w
  exact .inr (.inl (by omega))

assert_kernel_only Invariant.cancel
assert_kernel_only classify
end
end TetraStereo.Clar.Quantum
