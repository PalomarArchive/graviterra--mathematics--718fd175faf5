module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBinLaw

@[expose] public section

/-! # Finite summation by parts for the binomial law -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

theorem avg_mul (t : ℝ) (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    avg t n (fun i => a * f i) = a * avg t n f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_add (t : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avg t n (fun i => f i + g i) = avg t n f + avg t n g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (t : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avg t n (fun i => f i - g i) = avg t n f - avg t n g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem size_bias (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg t (n+1) (fun i => i * f i) = ((n:ℝ)+1)*t*avg t n (fun i => f (i+1)) := by
  induction n generalizing f with
  | zero =>
    rw [avg_step,avg_zero,avg_zero,avg_zero]
    norm_num
  | succ n ih =>
    rw [avg_step,ih]
    have e (i : ℕ) : ↑(i+1) * f (i+1) = i * f (i+1) + f (i+1) := by push_cast; ring
    simp only [e]
    rw [avg_add,ih,avg_step t n (fun i => f (i+1))]
    push_cast
    ring

def centered (t : ℝ) (n i : ℕ) := (i:ℝ) - n*t

theorem stein (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg t (n+1) (fun i => centered t (n+1) i * f i) =
      ((n:ℝ)+1)*variance t * avg t n (fun i => f (i+1) - f i) := by
  simp only [centered,sub_mul]
  rw [avg_sub,size_bias,avg_mul,avg_step t n f,avg_sub]
  unfold variance
  push_cast
  ring

assert_kernel_only stein

end Bin

end
end TetraStereo.Clar.Hidden
