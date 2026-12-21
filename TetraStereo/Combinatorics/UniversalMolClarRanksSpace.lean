module

public import TetraStereo.Combinatorics.UniversalMolClarRanksTables

@[expose] public section

/-! # A common Gram bound for a signed diagonal difference

A relation among the rows of a positive matrix's Gram factor also
annihilates the rows of every positive summand. Thus if a single
matrix dominates two Grams whose difference is diagonal with all
diagonal entries nonzero, it has at least as many columns as rows.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} [Fintype H] {i j r s : ℕ}

theorem nonnegative (v : Ens H i) (b : H → ℂ) :
    0 ≤ (test (gram v) b).re := by
  rw [test_gram,Complex.re_sum]
  exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem vanishing (v : Ens H i) (b : H → ℂ) (h : (test (gram v) b).re ≤ 0) :
    ∑ j, b j • v j = 0 := by
  have e := h.antisymm (nonnegative v b)
  rw [test_gram,Complex.re_sum] at e
  simp only [Complex.ofReal_re] at e
  funext k
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp e k (mem_univ _))

theorem test_decompose (u : Ens H s) (v : Ens H i) (w : Ens H j)
    (h : ∀ a c, gram u a c + gram u a c = gram v a c + gram w a c) (b : H → ℂ) :
    test (gram u) b + test (gram u) b = test (gram v) b + test (gram w) b := by
  unfold test
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun c _ => by rw [← mul_add,← mul_add,h]

theorem annihilate (u : Ens H s) (v : Ens H i) (w : Ens H j)
    (h : ∀ a c, gram u a c + gram u a c = gram v a c + gram w a c)
    (b : H → ℂ) (rel : ∑ a, b a • u a = 0) (c : H) :
    ∑ a, b a * gram v c a = 0 := by
  have t : test (gram u) b = 0 := by rw [test_gram,rel];simp
  have e := congrArg Complex.re (test_decompose u v w h b)
  rw [t,zero_add,Complex.zero_re,Complex.add_re] at e
  have z := vanishing v b (by linarith [nonnegative w b])
  simp only [gram,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have m := congrFun z k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at m
  simp_rw [mul_left_comm _ (conj (v c k))]
  rw [← mul_sum,m,mul_zero]

theorem common_bound (u : Ens H s) (v v' : Ens H i) (w w' : Ens H j)
    (hv : ∀ a c, gram u a c + gram u a c = gram v a c + gram v' a c)
    (hw : ∀ a c, gram u a c + gram u a c = gram w a c + gram w' a c)
    (off : ∀ a c, a ≠ c → gram v a c - gram w a c = 0)
    (diag : ∀ a, gram v a a - gram w a a ≠ 0) : Fintype.card H ≤ s := by
  have hu : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro b rel a
    have l := annihilate u v v' hv b rel a
    have m := annihilate u w w' hw b rel a
    have e : ∑ c, b c * (gram v a c - gram w a c) = 0 := by
      simp only [mul_sub,sum_sub_distrib,l,m,sub_zero]
    rw [sum_eq_single_of_mem a (mem_univ _) (fun c _ n => by rw [off _ _ n.symm,mul_zero])] at e
    exact (mul_eq_zero.mp e).resolve_right (diag a)
  simpa using hu.fintype_card_le_finrank

assert_kernel_only annihilate
assert_kernel_only common_bound
end
end TetraStereo.Clar.Quantum.Ranks
