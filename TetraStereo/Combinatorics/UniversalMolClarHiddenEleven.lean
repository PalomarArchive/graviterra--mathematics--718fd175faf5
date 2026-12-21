module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenEnvelope

@[expose] public section

/-! # A universal strict finite-cap obstruction at success two thirds -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {t d : ℝ} {k n : ℕ}

private theorem polynomial {x s b : ℝ} (p : 0 ≤ x)
    (q : 0 ≤ s) (u : s ≤ 1) (r : 0 ≤ b) (v : b ≤ s) (m : x*b = (x-1)*s) :
    x*s*(36-b)^2 ≤ 1225*x + 71 := by
  have e : (36-b)^2 ≤ 1296-71*b := by nlinarith [mul_nonneg r (sub_nonneg.mpr (v.trans u))]
  have f : s*(1296-71*s) ≤ 1225 := by
    linarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 1225-71*s by linarith)]
  have g : s^2 ≤ 1 := pow_le_one₀ q u
  linarith only [g,mul_le_mul_of_nonneg_left e (mul_nonneg p q),mul_le_mul_of_nonneg_left f p,
    congrArg (s * ·) m]

private theorem below {x c : ℝ} (h : 1 ≤ x) (a : 0 < c) (w : (28*x+8)*c^2 ≤ 9)
    (e : x*t^2 ≤ 1/11) :
    t * (2*x*c*(1-(x-1)*(11*t^2/12)/3)) < 1/3 := by
  have p : 0 ≤ x := by linarith
  let s := 11*x*t^2
  let b := 11*(x-1)*t^2
  have g : x*s*(36-b)^2 ≤ 1225*x+71 :=
    polynomial p (by unfold s; positivity) (by unfold s; linarith)
      (by have := sub_nonneg.mpr h; unfold b; positivity)
      (by unfold b s; linarith only [sq_nonneg t]) (by unfold b s; ring)
  have f : (1225*x+71)*c^2 < 396 := by
    have y : 1225*x+71 < 44*(28*x+8) := by linarith
    linarith only [w,mul_lt_mul_of_pos_right y (pow_pos a 2)]
  have z := (mul_le_mul_of_nonneg_right g (sq_nonneg c)).trans_lt f
  unfold s b at z
  have r : (t * (2*x*c*(1-(x-1)*(11*t^2/12)/3)))^2 < (1/3:ℝ)^2 := by
    linarith only [z]
  nlinarith only [r]

theorem eleven (lo : 0 ≤ t) (hi : t ≤ 1) (e : k*t^2 ≤ 1/11) :
    majority t (2*k) < 2/3 := by
  rw [series_eq lo hi]
  by_cases h : k = 0
  · norm_num [h,series]
  have a : 1 ≤ k := by omega
  have f := series_upper (sq_nonneg t) (pow_le_one₀ lo hi) e
  have z := below (by exact_mod_cast a : (1:ℝ) ≤ k) (central_pos k) (central_bounds a).2 e
  linarith only [z,mul_le_mul_of_nonneg_left f lo]

assert_kernel_only eleven

end
end TetraStereo.Clar.Hidden
