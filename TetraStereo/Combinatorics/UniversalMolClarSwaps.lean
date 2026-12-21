module

public import TetraStereo.Combinatorics.UniversalMolClarTransfer

@[expose] public section

/-! # Two-spin tests and positive witnesses

A local witness is a linear combination of identity and pair exchanges
whose quadratic form is nonnegative and vanishes exactly on the code.
Only the diagonal three Pauli correlations are required for each pair.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {U H L : Type*} [Fintype U] [DecidableEq U]

def exchange (i j : U) (x : Spin U) : Spin U := fun k => x (Equiv.swap i j k)
omit [Fintype U] in
theorem exchange_inv (i j : U) (x : Spin U) : exchange i j (exchange i j x) = x := by
  funext k
  simp [exchange]
def switch (i j : U) : Equiv.Perm (Spin U) :=
  ⟨exchange i j,exchange i j,exchange_inv i j,exchange_inv i j⟩

def swap (i j : U) : Obs (Spin U) := fun x y => if y = exchange i j x then 1 else 0
def both (i j : U) (a : Letter) : Word U := fun k => if k = i ∨ k = j then a else one
def Exchanges (M : Obs (Spin U)) :=
  M = eye ∨ ∃ i j : U, i ≠ j ∧ M = swap i j

def HasWitness [Fintype L] (V : Code L (Spin U)) :=
  ∃ M : Obs (Spin U), Span Exchanges M ∧
    (∀ v, 0 ≤ (form v v M).re) ∧ (∀ v, (form v v M).re = 0 ↔ InCode V v)

theorem weight_both (i j : U) (a : Letter) : weight (both i j a) ≤ 2 := by
  classical
  have sub : (univ.filter fun k => both i j a k ≠ one) ⊆ {i,j} := by
    intro k hk
    simp only [mem_insert,mem_singleton]
    by_contra n
    exact (mem_filter.mp hk).2 (ite_eq_right n)
  exact (card_le_card sub).trans (card_le_two)

theorem pair_entry {i j : U} (ne : i ≠ j) (a : Letter) (x y : Spin U) :
    matrix (both i j a) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then
        entry (x i) (y i) a * entry (x j) (y j) a else 0 := by
  split
  next ok =>
    simp only [matrix,tens,Function.comp_apply,pauli]
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _
      (mem_erase.mpr ⟨Ne.symm ne,mem_univ j⟩)]
    have e : ∏ k ∈ (univ.erase i).erase j, entry (x k) (y k) (both i j a k) = 1 := by
      apply prod_eq_one
      intro k hk
      obtain ⟨nj,hk⟩ := mem_erase.mp hk
      have ni := (mem_erase.mp hk).1
      simp [both,ni,nj,entry,ok k ni nj]
    rw [e]
    simp [both]
  next no =>
    push Not at no
    obtain ⟨k,ni,nj,ne'⟩ := no
    apply prod_eq_zero (mem_univ k)
    simp [both,ni,nj,pauli,entry,ne']

theorem swap_pauli {i j : U} (ne : i ≠ j) :
    swap i j = scaled (1/2) (eye + matrix (both i j X) +
      matrix (both i j Y) + matrix (both i j Z)) := by
  funext x y
  have eq : x = y ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y i ∧ x j = y j := by
    constructor
    · rintro rfl; simp
    · rintro ⟨e,h,g⟩
      funext k
      by_cases hi : k = i
      · rwa [hi]
      by_cases hj : k = j
      · rwa [hj]
      exact e k hi hj
  have ch : y = exchange i j x ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x j = y i ∧ x i = y j := by
    constructor
    · rintro rfl
      simp [exchange,Equiv.swap_apply_def]
      intro k hi hj
      simp [hi,hj]
    · rintro ⟨e,h,g⟩
      funext k
      by_cases hi : k = i
      · simp [hi,exchange,h]
      by_cases hj : k = j
      · simp [hj,exchange,g]
      simp [exchange,Equiv.swap_apply_def,hi,hj,e k hi hj]
  simp only [scaled,Pi.add_apply,swap,eye,pair_entry ne,eq,ch]
  by_cases ok : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [eq_true ok,ite_true,true_and]
    cases x i <;> cases y i <;> cases x j <;> cases y j <;>
      simp [entry,sign,Complex.I_mul_I] <;> norm_num
  · simp [ok]

theorem form_swap (v : Spin U → ℂ) (i j : U) :
    form v v (swap i j) = ∑ x, conj (v x) * v (exchange i j x) := by
  simp [form,swap]

theorem form_add [Fintype H] (v : H → ℂ) (M N : Obs H) :
    form v v (M+N) = form v v M + form v v N := by
  simp [form,mul_add,sum_add_distrib]

theorem form_sum [Fintype H] {I : Type*} [Fintype I] (v : H → ℂ) (M : I → Obs H) :
    form v v (∑ i, M i) = ∑ i, form v v (M i) := by
  simp only [form,Finset.sum_apply,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

assert_kernel_only swap_pauli
assert_kernel_only form_swap
end
end TetraStereo.Clar.Quantum
