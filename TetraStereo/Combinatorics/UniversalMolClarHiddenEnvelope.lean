module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBounds

@[expose] public section

/-! # Two affine estimates on the finite majority series -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {t d : ℝ} {k n : ℕ}

private theorem tangent (p : 0 ≤ d) (u : d ≤ 1) (e : k*d ≤ 1/11) :
    (1-d)^k ≤ 1 - (k:ℝ)*(11*d/12) := by
  have f := one_add_mul_le_pow (show -2 ≤ d by linarith) k
  have g : (1-d)^k * (1 + (k:ℝ)*d) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left f (pow_nonneg (sub_nonneg.mpr u) k)).trans
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr u) (by positivity)) (by nlinarith)
  apply (mul_le_mul_iff_left₀ (show 0 < 1+(k:ℝ)*d by positivity)).mp
  linarith only [g,mul_le_mul_of_nonneg_left e (show 0 ≤ (k:ℝ)*d by positivity)]

private theorem line (a : ℝ) (k : ℕ) :
    ∑ i ∈ range k, central i * (1 - (i:ℝ)*a) =
      2*k * central k * (1-((k:ℝ)-1)*a/3) := by
  simp only [mul_sub,mul_one,←mul_assoc,sum_sub_distrib,←sum_mul,central_mass,central_moment]
  ring

theorem series_lower (u : d ≤ 1) (k : ℕ) :
    2*k * central k * (1-((k:ℝ)-1)*d/3) ≤ series d k := by
  rw [←line]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (central_pos i).le
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -d by linarith) i

theorem series_upper (p : 0 ≤ d) (u : d ≤ 1) (e : k*d ≤ 1/11) :
    series d k ≤ 2*k * central k * (1-((k:ℝ)-1)*(11*d/12)/3) := by
  rw [←line]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (central_pos i).le
  apply tangent p u
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) p).trans e

assert_kernel_only series_lower
assert_kernel_only series_upper

end
end TetraStereo.Clar.Hidden
