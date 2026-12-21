module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenStein

@[expose] public section

/-! # Centered binomial moments through order four -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

theorem mean_zero (t : ℝ) (n : ℕ) : avg t n (centered t n) = 0 := by
  cases n with
  | zero => simp [avg_zero,centered]
  | succ n => simpa only [mul_one,sub_self,avg_const,mul_zero] using stein t n (fun _ => 1)

theorem moment_two (t : ℝ) (n : ℕ) : avg t n (fun i => (centered t n i)^2) = n*variance t := by
  cases n with
  | zero => simp [avg_zero,centered]
  | succ n =>
    have w (i) : centered t (n+1) (i+1) - centered t (n+1) i = 1 := by
      unfold centered
      push_cast
      ring
    simpa only [w,avg_const,mul_one,←sq,Nat.cast_succ] using stein t n (centered t (n+1))

theorem moment_four (t : ℝ) (n : ℕ) :
    avg t n (fun i => (centered t n i)^4) = n*variance t * (3*(n:ℝ)*variance t + 1 - 6*variance t) := by
  cases n with
  | zero => simp [avg_zero,centered]
  | succ n =>
    have w (i) : (centered t (n+1) (i+1))^3 - (centered t (n+1) i)^3 =
        3*(centered t n i)^2 + (3-6*t)*centered t n i + (1-3*variance t) := by
      unfold centered variance
      push_cast
      ring
    have e := stein t n (fun i => (centered t (n+1) i)^3)
    simp only [w,←pow_succ',avg_add,avg_mul,avg_const,moment_two,mean_zero] at e
    rw [e]
    push_cast
    ring

theorem fourth_le (p : 0 < t) (q : t < 1) (n : ℕ) :
    avg t n (fun i => (centered t n i)^4) ≤ n * (n*variance t) := by
  rcases n with _|n
  · simp [moment_four]
  rw [moment_four,mul_comm _ (_*variance t)]
  have h := var_pos p q
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.cast_succ]
  have e := mul_le_mul_of_nonneg_left (var_max t) (Nat.cast_nonneg n)
  linarith only [e,h,Nat.cast_nonneg (α := ℝ) n]

assert_kernel_only moment_four
assert_kernel_only fourth_le

end Bin

end
end TetraStereo.Clar.Hidden
