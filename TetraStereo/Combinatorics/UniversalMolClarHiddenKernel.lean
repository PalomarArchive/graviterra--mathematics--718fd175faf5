module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenGeometric

@[expose] public section

/-! # Weight near the crossing is exactly of order inverse square root -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ} {a b : ℝ}

def lowerK (a b : ℝ) := (1/2) * min (Real.exp (-a)) (Real.exp (-b))

def upperK (t a b : ℝ) := (1 / (2 * Real.sqrt (variance t))) * (limit a + limit b)

def near (t a b : ℝ) (n : ℕ) := avg t n (fun j => decay a b (centered t n j))

theorem lowerK_pos (a b : ℝ) : 0 < lowerK a b :=
  mul_pos (by norm_num) (lt_min (Real.exp_pos _) (Real.exp_pos _))

theorem upperK_pos (u : 0 < t) (v : t < 1) (p : 0 < a) (q : 0 < b) :
    0 < upperK t a b := by
  have h := var_pos u v
  exact mul_pos (by positivity) (add_pos (limit_pos p) (limit_pos q))

theorem decay_pos (a b x : ℝ) : 0 < decay a b x := lt_min (Real.exp_pos _) (Real.exp_pos _)

theorem near_lower (u : 0 < t) (v : t < 1) (p : 0 < a) (q : 0 < b) (n : ℕ) :
    lowerK a b ≤ width n * near t a b n := by
  have m := mode_close u v n
  have e : min (Real.exp (-a)) (Real.exp (-b)) ≤ decay a b (centered t n (mode t n)) := by
    apply min_le_min <;> apply Real.exp_le_exp.mpr
    · linarith only [mul_le_mul_of_nonneg_left m.1 p.le]
    linarith only [mul_le_mul_of_nonneg_left m.2 q.le]
  apply le_trans (mul_le_mul (density_lower u v n) e
    (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
    (mul_nonneg (width_pos n).le (mass_nn u.le v.le n _)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (width_pos n).le
  exact single_le_sum (f := fun i => mass t n i * decay a b (centered t n i))
    (fun i _ => mul_nonneg (mass_nn u.le v.le n i) (decay_pos _ _ _).le)
    (mem_range.mpr (Nat.lt_succ_of_le (mode_ok u v n)))

theorem near_upper (u : 0 < t) (v : t < 1) (p : 0 < a) (q : 0 < b) (n : ℕ) :
    width n * near t a b n ≤ upperK t a b := by
  unfold upperK
  apply le_trans _ (mul_le_mul_of_nonneg_left (geometric p q t n) (by positivity))
  rw [near,avg,mul_sum,mul_sum]
  refine sum_le_sum fun j h => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_upper u v (Nat.le_of_lt_succ (mem_range.mp h)))
    (decay_pos _ _ _).le

assert_kernel_only near_lower
assert_kernel_only near_upper

end Bin

end
end TetraStereo.Clar.Hidden
