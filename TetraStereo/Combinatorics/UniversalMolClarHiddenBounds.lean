module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCentral

@[expose] public section

/-! # Elementary two-sided estimates for normalized central binomial coefficients -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

theorem central_one : central 1 = 1/2 := by
  have e := central_step 0
  rw [central_zero] at e
  norm_num at e
  linarith only [e]

private theorem bounds_step {x a b : ℝ} (p : 1 ≤ x)
    (h : 2*(x+1)*b = (2*x+1)*a)
    (e : 5 ≤ 4*(4*x+1)*a^2 ∧ (28*x+8)*a^2 ≤ 9) :
    5 ≤ 4*(4*(x+1)+1)*b^2 ∧ (28*(x+1)+8)*b^2 ≤ 9 := by
  have f : 0 < (2*(x+1))^2 := by
    have t : 0 < x+1 := by linarith
    positivity
  constructor
  · apply (mul_le_mul_iff_right₀ f).mp
    have g := congrArg (fun y => 4*(4*(x+1)+1)*y^2) h
    linarith only [g,mul_le_mul_of_nonneg_left e.1 f.le,sq_nonneg a]
  apply (mul_le_mul_iff_right₀ f).mp
  have g := congrArg (fun y => (28*(x+1)+8)*y^2) h
  linarith only [g,mul_le_mul_of_nonneg_left e.2 f.le,mul_nonneg (sub_nonneg.mpr p) (sq_nonneg a)]

theorem central_bounds {k : ℕ} (h : 1 ≤ k) :
    5 ≤ 4*(4*(k:ℝ)+1)*(central k)^2 ∧ (28*(k:ℝ)+8)*(central k)^2 ≤ 9 := by
  induction k, h using Nat.le_induction with
  | base => norm_num [central_one]
  | succ k hk ih =>
    rw [Nat.cast_succ]
    exact bounds_step (by exact_mod_cast hk) (central_step k) ih

assert_kernel_only central_bounds

end
end TetraStereo.Clar.Hidden
