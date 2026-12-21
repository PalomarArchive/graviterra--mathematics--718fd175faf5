module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCompare

@[expose] public section

/-! # The squared Hellinger loss has twice the decay exponent -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri}

/-- Twice the usual squared Hellinger distance. -/
def rootLoss {K : Type*} [Fintype K] (P Q : K → ℝ) :=
  ∑ z, (Real.sqrt (P z) - Real.sqrt (Q z)) ^ 2

theorem sqrt_gap (A B : ℂ) :
    (Real.sqrt (Complex.normSq (Quantum.Dimer.d * (A+B))) -
      Real.sqrt (Complex.normSq (Quantum.Dimer.d * (A-B)))) ^ 2 ≤ 2 * ‖A‖^2 := by
  have h := abs_norm_sub_norm_le (Quantum.Dimer.d * (A+B)) (-(Quantum.Dimer.d * (A-B)))
  rw [norm_neg,sub_neg_eq_add,←mul_add,show A+B+(A-B) = 2*A by ring,
    norm_mul _ (2*A),norm_mul (2:ℂ),Complex.norm_ofNat] at h
  have d : ‖Quantum.Dimer.d‖ ^ 2 = (1:ℝ)/2 := by
    apply Complex.ofReal_injective
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,Quantum.Dimer.d_real,
      Quantum.Dimer.d_sq]
    norm_num
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by rw [mul_pow,d];ring)

theorem Layout.roots (f : ∀ i, Frame (F i)) (d : ∀ k, Dominates ((l.groups (gauge F)).1 k)) :
    rootLoss (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) ≤ 2 * (3/5:ℝ) ^ n := by
  rw [seen_row,seen_row,rootLoss]
  calc
    _ ≤ ∑ z, (2 * (3/5:ℝ)^n) * ‖observed F (l.branch true) z‖ ^ 2 := by
      apply sum_le_sum
      intro z _
      simp only [table,l.interference,phase,Bool.false_eq_true,ite_false,ite_true,one_mul,
        neg_mul,←sub_eq_add_neg]
      by_cases h : observed F (l.branch true) z = 0
      · simp [h]
      apply (sqrt_gap _ _).trans
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have a := pow_le_pow_left₀ (norm_nonneg _) (l.dom d z h) 2
      rwa [mul_pow,←pow_mul,Nat.mul_comm n,pow_mul,dom_base] at a
    _ = _ := by rw [←mul_sum,l.branch_dist f,mul_one]

theorem Layout.compare_tv (f : ∀ i, Frame (F i)) (d : ∀ k, Dominates ((l.groups (gauge F)).1 k)) :
    variation (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) ≤ binaryBase true ^ n := by
  rw [seen_row,seen_row,variation]
  calc
    _ ≤ ∑ z, binaryBase true ^ n * ‖observed F (l.branch true) z‖ ^ 2 := by
      apply sum_le_sum
      intro z _
      apply (l.bound z).trans
      by_cases h : observed F (l.branch true) z = 0
      · simp [h]
      rw [sq,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (l.dom d z h) (norm_nonneg _)
    _ = _ := by rw [←mul_sum,l.branch_dist f,mul_one]

assert_kernel_only Layout.roots
assert_kernel_only Layout.compare_tv

end
end TetraStereo.Clar.Hidden
