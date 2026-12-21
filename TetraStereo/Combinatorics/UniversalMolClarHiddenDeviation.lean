module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenMoments

@[expose] public section

/-! # An elementary lower and upper bound on binomial mean absolute deviation -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def mad (t : ℝ) (n : ℕ) := avg t n (fun i => |centered t n i|)

private theorem quartic (s x : ℝ) (h : 0 ≤ s) :
    (3*s)*x^2 ≤ (2*s*Real.sqrt s)*|x| + x^4 := by
  have u := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - Real.sqrt s)))
    (show 0 ≤ |x| + 2*Real.sqrt s by positivity)
  have e : (3*s)*|x|^2 ≤ (2*s*Real.sqrt s)*|x| + |x|^4 := by
    linarith only [u,congrArg (fun y => |x|^2*y) (Real.sq_sqrt h),
      congrArg (fun y => |x| * Real.sqrt s*y) (Real.sq_sqrt h)]
  simpa only [sq_abs,show |x|^4 = x^4 by rw [show 4=2*2 from rfl,pow_mul,sq_abs,pow_mul]] using e

theorem mad_lower (p : 0 < t) (q : t < 1) (n : ℕ) :
    n*variance t ≤ Real.sqrt n * mad t n := by
  by_cases h : n = 0
  · simp [h]
  have z : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have a := avg_mono p.le q.le (fun i => quartic n (centered t n i) z.le) n
  rw [avg_add,avg_mul,avg_mul,moment_two] at a
  unfold mad
  apply (mul_le_mul_iff_right₀ z).mp
  linarith only [a,fourth_le p q n]

theorem mad_upper (p : 0 < t) (q : t < 1) (n : ℕ) :
    mad t n ≤ Real.sqrt (n * variance t) := by
  by_cases h : n = 0
  · simp [h,mad,avg_zero,centered]
  have s := var_pos p q
  have m := mul_pos (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero h) s
  let z := Real.sqrt (n * variance t)
  have e : z^2 = n*variance t := Real.sq_sqrt m.le
  have u (i) : (2*z)*|centered t n i| ≤ z^2 + (centered t n i)^2 := by
    linarith only [sq_nonneg (z-|centered t n i|),sq_abs (centered t n i)]
  have a := avg_mono p.le q.le u n
  rw [avg_mul,avg_add,avg_const,moment_two] at a
  change _ ≤ z
  unfold mad
  apply (mul_le_mul_iff_right₀ (show 0 < z from Real.sqrt_pos.mpr m)).mp
  linarith only [a,e]

assert_kernel_only mad_lower
assert_kernel_only mad_upper

end Bin

end
end TetraStereo.Clar.Hidden
