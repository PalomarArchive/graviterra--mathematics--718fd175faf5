module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenModal

@[expose] public section

/-! # Uniform finite binomial bounds with inverse square-root scale -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def width (n : ℕ) := Real.sqrt ((n:ℝ)+1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem mode_close (p : 0 < t) (q : t < 1) (n : ℕ) :
    -1 ≤ centered t n (mode t n) ∧ centered t n (mode t n) ≤ 1 := by
  unfold centered
  constructor <;> linarith [mode_floor p n]

theorem density_lower (p : 0 < t) (q : t < 1) (n : ℕ) :
    1/2 ≤ width n * mass t n (mode t n) := by
  have h := mad_lower p q (n+1)
  rw [←modal p q,Nat.cast_succ] at h
  have g := var_pos p q
  apply (mul_le_mul_iff_right₀ (show 0 < ((n:ℝ)+1)*variance t by positivity)).mp
  unfold width
  linarith only [h]

theorem density_upper (p : 0 < t) (q : t < 1) (h : j ≤ n) :
    width n * mass t n j ≤ 1 / (2 * Real.sqrt (variance t)) := by
  have a := (cut_le p q h).trans (mad_upper p q (n+1))
  rw [Nat.cast_succ,Real.sqrt_mul (by positivity)] at a
  have v := var_pos p q
  have m := width_pos n
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < width n * Real.sqrt (variance t) by positivity)).mp
  rw [show width n * Real.sqrt (variance t) * (width n * mass t n j * (2 * Real.sqrt (variance t))) =
    2 * (width n)^2 * (Real.sqrt (variance t))^2 * mass t n j by ring,
    width,Real.sq_sqrt (by positivity),Real.sq_sqrt v.le,mul_one]
  exact a

assert_kernel_only density_lower
assert_kernel_only density_upper

end Bin

end
end TetraStereo.Clar.Hidden
