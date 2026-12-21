module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenHalf

@[expose] public section

/-! # Rational certificates for the sides of the midpoint in the two Pauli alphabets -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

theorem xz_location : 3/14 < meet (9/20) (1/12) := by
  have a := Real.log_neg (by positivity : 0 < (27/5:ℝ)^3*(3/5)^11) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at a
  have b : chord (9/20) (1/12) (3/14) < 0 := by
    unfold chord
    norm_num at a ⊢
    linarith only [a]
  rw [slope_sign (by norm_num) (by norm_num) (by norm_num)] at b
  exact sub_neg.mp (neg_of_mul_neg_left b (tilt_pos (by norm_num) (by norm_num) (by norm_num)).le)

theorem xyz_location : meet (13/20) (5/12) < 107/200 := by
  have a := Real.log_pos (by norm_num : 1 < (39/25:ℝ)^107*(3/5)^93)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at a
  have b : 0 < chord (13/20) (5/12) (107/200) := by
    unfold chord
    norm_num at a ⊢
    linarith only [a]
  rw [slope_sign (by norm_num) (by norm_num) (by norm_num)] at b
  exact sub_pos.mp (pos_of_mul_pos_left b (tilt_pos (by norm_num) (by norm_num) (by norm_num)).le)

theorem half_off (r : Bool) : slope (high r false) (high r true) (1/2) ≠ 0 := by
  intro u
  cases r
  · have f := half_poly (by norm_num : (0:ℝ) < 5/12) (by norm_num : (5:ℝ)/12 < 13/20)
      (by norm_num) u
    have g := meet_inside (by norm_num : (0:ℝ) < 5/12) (by norm_num : (5:ℝ)/12 < 13/20)
      (by norm_num)
    nlinarith only [f,xyz_location,g.1]
  have f := half_poly (by norm_num : (0:ℝ) < 1/12) (by norm_num : (1:ℝ)/12 < 9/20)
    (by norm_num) u
  nlinarith only [f,xz_location]

assert_kernel_only half_off

end Bin

end
end TetraStereo.Clar.Hidden
