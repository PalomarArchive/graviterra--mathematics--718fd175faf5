module

public import TetraStereo.Combinatorics.UniversalMolClarRepresentatives

@[expose] public section

/-! # No physical word beats the local costs

Use two global symmetries of the dimer code, simultaneous bit flip
and parity. A nonvanishing word must have equal letter parities.
Below weight three this leaves only the identity and equal-axis
pairs, with symmetric compression.
-/
namespace TetraStereo.Clar.Quantum.Ring
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

def count (w : Word Site) (a : Letter) := ∑ i, if w i = a then 1 else (0 : ℕ)
def reverseBits (x : State) : State := fun i => !x i
def complement : Equiv.Perm State :=
  ⟨reverseBits,reverseBits,by intro x;funext i;simp [reverseBits],
    by intro x;funext i;simp [reverseBits]⟩
def parity (x : State) := ∏ i, (sgn (x i) : ℂ)

theorem weight_count (w : Word Site) :
    weight w = count w X + count w Y + count w Z := by
  simp only [weight,card_filter,count,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases w i <;> decide

theorem anti (a : Bool) (x : State) : V a (complement x) = -V a x := by
  have e : ∀ a : Bool, ∀ x : State, raw a (reverseBits x) = -raw a x := by
    intro a
    apply on_bits
    revert a
    decide +kernel
  change V a (reverseBits x) = _
  simp [V,e]

theorem odd_parity (a : Bool) (x : State) : parity x * V a x = -V a x := by
  have e : ∀ a : Bool, ∀ x : State, (∏ i, sgn (x i)) * raw a x = -raw a x := by
    intro a
    apply on_bits
    revert a
    decide +kernel
  rw [V,mul_left_comm,parity,← Int.cast_prod,← Int.cast_mul,e,Int.cast_neg,mul_neg]

theorem flip_sign (w : Word Site) (x y : State) :
    matrix w (complement x) (complement y) = (-1 : ℂ)^(count w Y + count w Z) * matrix w x y := by
  simp only [matrix,tens,Function.comp_apply,count,← sum_add_distrib,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  change pauli (w j) (!(x j)) (!(y j)) = _
  cases w j <;> cases x j <;> cases y j <;> simp [pauli,entry,sign]

theorem parity_sign (w : Word Site) (x y : State) :
    parity x * parity y * matrix w x y =
      (-1 : ℂ)^(count w X + count w Y) * matrix w x y := by
  simp only [matrix,tens,Function.comp_apply,count,parity,← sum_add_distrib,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  cases w j <;> cases x j <;> cases y j <;> simp [pauli,entry,sign,sgn]

theorem conj_sign (w : Word Site) (x y : State) :
    conj (matrix w x y) = (-1 : ℂ)^(count w Y) * matrix w x y := by
  simp only [matrix,tens,Function.comp_apply,count,map_prod,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  cases w j <;> cases x j <;> cases y j <;> simp [pauli,entry,sign]

theorem real_code (a : Bool) (x : State) : conj (V a x) = V a x := is_real a x

theorem even_flip (w : Word Site) (h : pull V (matrix w) ≠ 0) :
    Even (count w Y + count w Z) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  apply mul_right_cancel₀ (show pull V (matrix w) a b ≠ 0 from hb)
  rw [one_mul,pull,form]
  conv_rhs =>
    rw [← Equiv.sum_comp complement]
    enter [2,x]
    rw [← Equiv.sum_comp complement]
  simp only [mul_sum,flip_sign,anti,map_neg,real_code]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem even_parity (w : Word Site) (h : pull V (matrix w) ≠ 0) :
    Even (count w X + count w Y) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  apply mul_right_cancel₀ (show pull V (matrix w) a b ≠ 0 from hb)
  rw [one_mul,pull,form]
  simp only [mul_sum,real_code]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm,← parity_sign]
  calc
    _ = (parity x * V a x) * (parity y * V b y) * matrix w x y := by ring
    _ = _ := by rw [odd_parity,odd_parity];ring

theorem symmetric (w : Word Site) (h : Even (count w Y)) :
    Sym (pull V (matrix w)) := by
  have e : (-1 : ℂ)^(count w Y) = 1 := h.neg_one_pow
  unfold Sym
  simp only [pull,form,real_code]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← hermitian,conj_sign,e,one_mul,mul_comm (V false _)]

theorem cheap : Cheap V := by
  intro w
  by_cases z : pull V (matrix w) = 0
  · rw [z];exact .zero
  by_cases hi : 3 ≤ weight w
  · apply (all_local _).mono
    rintro O ⟨a,rfl⟩
    exact ⟨a,by cases a <;> simp [price] <;> omega,rfl⟩
  have fl := Nat.even_iff.mp (even_flip w z)
  have par := Nat.even_iff.mp (even_parity w z)
  have wt := weight_count w
  by_cases lo : 2 ≤ weight w
  · apply (sym_span (symmetric w (Nat.even_iff.mpr (by omega)))).mono
    rintro O ⟨a,ha,rfl⟩
    exact ⟨a,by cases a <;> simp_all [price],rfl⟩
  · have none : weight w = 0 := by omega
    have eq : w = fun _ => one := by
      funext i
      by_contra n
      have pos : 0 < weight w := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩
      omega
    rw [eq,matrix_one,ortho.2]
    exact .smul _ (.atom ⟨one,Nat.zero_le _,pauli_one.symm⟩)

assert_kernel_only even_flip
assert_kernel_only even_parity
assert_kernel_only cheap
end
end TetraStereo.Clar.Quantum.Ring
