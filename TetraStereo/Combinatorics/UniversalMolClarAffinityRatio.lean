module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityDifference

@[expose] public section

/-! # Controlling the common support of real Pauli matching readouts -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

def multiplier (b : Bool) : ℝ := if b then 2 else 1

theorem ratio (h : ∀ i, C i ≠ 2) (b : Bool) (fixed : b = true → fixedColor C)
    (s t : Bool) : multiplier b ^ 2 * level C s ≤ 4 * level C t := by
  cases b
  · have d : (2:ℝ) ^ hits C s ≤ (2:ℝ) ^ (hits C t+2) :=
      pow_le_pow_right₀ (by norm_num) (hits_close h s t)
    rw [pow_add] at d
    norm_num [level,multiplier]
    linarith
  unfold level
  rw [hits_fixed (fixed rfl) s t]
  norm_num [multiplier]

theorem cross_control (p : Palette F C) (h : ∀ i, C i ≠ 2)
    (b : Bool) (fixed : b = true → fixedColor C) (s t : Bool) (z : Site → Bool) :
    multiplier b * (conj (term F s z) * term F t z).re ≤ 2 * Complex.normSq (term F t z) := by
  by_cases a : term F s z = 0
  · simp only [a,map_zero,zero_mul,Complex.zero_re,mul_zero]
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  by_cases d : term F t z = 0
  · simp [d]
  have u := ratio h b fixed s t
  rw [←level_nonzero p s z a,←level_nonzero p t z d,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at u
  have w : multiplier b * ‖term F s z‖ ≤ 2 * ‖term F t z‖ :=
    le_of_sq_le_sq (by rw [mul_pow,mul_pow]; nlinarith only [u]) (by positivity)
  have m : 0 ≤ multiplier b := by cases b <;> norm_num [multiplier]
  calc
    _ ≤ multiplier b * ‖conj (term F s z) * term F t z‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm _) m
    _ = multiplier b * ‖term F s z‖ * ‖term F t z‖ := by
      rw [norm_mul,Complex.norm_conj,mul_assoc]
    _ ≤ 2 * ‖term F t z‖ * ‖term F t z‖ := mul_le_mul_of_nonneg_right w (norm_nonneg _)
    _ = _ := by rw [Complex.normSq_eq_norm_sq,sq,mul_assoc]

theorem binary_one (p : Palette F C) (r : RealRows F) (h : ∀ i, C i ≠ 2)
    (b : Bool) (fixed : b = true → fixedColor C) (z : Site → Bool) :
    Real.sqrt 240 * (‖block F false z‖ * ‖block F true z‖) +
        multiplier b * (conj (term F false z) * term F true z).re ≤
      Complex.normSq (term F false z) + Complex.normSq (term F true z) := by
  have j := cross_control p h b fixed false true z
  have k := cross_control p h b fixed true false z
  rw [real_term r,mul_comm (term F true z),←real_term r false z,Complex.normSq_conj] at k
  rw [real_difference r,←le_sub_iff_add_le,abs_le]
  constructor <;> linarith

assert_kernel_only binary_one

end
end TetraStereo.Clar.Affinity
