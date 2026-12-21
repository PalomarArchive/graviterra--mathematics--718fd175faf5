module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenRoot

@[expose] public section

/-! # A one-sided Hellinger potential under coarsening -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {a b : ℝ}

/-- One-sided squared difference of square roots. -/
def deficit (a b : ℝ) : ℝ := max (Real.sqrt a - Real.sqrt b) 0 ^ 2

theorem deficit_ge (a b : ℝ) : 0 ≤ deficit a b := sq_nonneg _

theorem deficit_le (a b : ℝ) : deficit a b ≤ (Real.sqrt a - Real.sqrt b)^2 := by
  unfold deficit
  rcases le_total (Real.sqrt a - Real.sqrt b) 0 with e|e
  · rw [max_eq_right e,zero_pow (by decide)]
    exact sq_nonneg _
  rw [max_eq_left e]

theorem deficit_mono {c : ℝ} (e : b ≤ c) : deficit a c ≤ deficit a b := by
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max (sub_le_sub_left (Real.sqrt_le_sqrt e) _) le_rfl

theorem deficit_mul (ha : 0 ≤ a) (u v : ℝ) :
    deficit (a*u) (a*v) = a * deficit u v := by
  unfold deficit
  rw [Real.sqrt_mul ha,Real.sqrt_mul ha,←mul_sub]
  rw [show max (Real.sqrt a * (Real.sqrt u - Real.sqrt v)) 0 =
    Real.sqrt a * max (Real.sqrt u - Real.sqrt v) 0 by
      rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero]]
  rw [mul_pow,Real.sq_sqrt ha]

theorem deficit_sum (p : ∀ z, 0 ≤ P z) (q : ∀ z, 0 ≤ Q z) :
    deficit (∑ z, P z) (∑ z, Q z) ≤ ∑ z, deficit (P z) (Q z) := by
  let D (z) := max (Real.sqrt (P z) - Real.sqrt (Q z)) 0
  have one (z) : P z ≤ Q z + 2 * (Real.sqrt (Q z) * D z) + D z ^ 2 := by
    have m : Real.sqrt (P z) ≤ Real.sqrt (Q z) + D z :=
      sub_le_iff_le_add'.mp (le_max_left _ _)
    have j := pow_le_pow_left₀ (Real.sqrt_nonneg _) m 2
    rw [Real.sq_sqrt (p z)] at j
    nlinarith only [j,Real.sq_sqrt (q z)]
  have m := sum_le_sum (s := univ) fun z _ => one z
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at m
  have cs : (∑ z, Real.sqrt (Q z) * D z) ≤
      Real.sqrt (∑ z, Q z) * Real.sqrt (∑ z, D z^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (sum_nonneg fun z _ => q z), Real.sq_sqrt (by positivity)]
    simpa only [fun z => Real.sq_sqrt (q z)] using
      sum_mul_sq_le_sq_mul_sq univ (fun z => Real.sqrt (Q z)) D
  have t : Real.sqrt (∑ z, P z) ≤ Real.sqrt (∑ z, Q z) + Real.sqrt (∑ z, D z^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (sum_nonneg fun z _ => p z),add_sq,
      Real.sq_sqrt (sum_nonneg fun z _ => q z),Real.sq_sqrt (by positivity)]
    linarith
  have j := max_le (sub_le_iff_le_add'.mpr t) (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ _) j 2).trans_eq (Real.sq_sqrt (by positivity))

assert_kernel_only deficit_sum

end
end TetraStereo.Clar.Hidden
