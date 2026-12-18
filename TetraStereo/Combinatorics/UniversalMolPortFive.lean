module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortReconstruction
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Five simultaneous return tests suffice for as many as 4298 states

An interpolant alternates between one and zero at 1/2, 1/3, 1/4,
1/7, 1/25 and 0. Its values between those nodes only matter at
reciprocals of integers. We check the initial indices exactly, then
bound the whole infinite tail by a pair of factorizations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

def five (x : ℚ) :=
  (103374600*x^5 - 115314134*x^4 + 43793141*x^3 - 6670864*x^2 + 352381*x)/5940

theorem five_one : five 1 = 709309/165 := by norm_num [five]

set_option maxRecDepth 4000 in
private theorem initial : ∀ d : Fin 26, 1 < d.val →
    0 ≤ five (d.val : ℚ)⁻¹ ∧ five (d.val : ℚ)⁻¹ ≤ 1 := by
  decide +kernel

private theorem tail_bounds (x : ℚ) (h : 26 ≤ x) : 0 ≤ five x⁻¹ ∧ five x⁻¹ ≤ 1 := by
  have nz : 0 < x := by linarith
  have mult : 0 < 5940*x^5 := by positivity
  have first : 5940*x^5 * five x⁻¹ =
      (x-7)*(x-3)*(352381*x^2 - 3147054*x + 4922600) := by
    unfold five
    field_simp
    ring
  have second : 5940*x^5 * (1 - five x⁻¹) =
      (x-25)*(x-4)*(x-2)*(5940*x^2 - 168241*x + 516873) := by
    unfold five
    field_simp
    ring
  constructor
  · apply (mul_le_mul_iff_right₀ mult).mp
    rw [mul_zero,first]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith only [h,sq_nonneg (x-26)])
  · apply sub_nonneg.mp
    apply (mul_le_mul_iff_right₀ mult).mp
    rw [mul_zero,second]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by linarith only [h,sq_nonneg (x-26)])

theorem five_bounds (d : ℕ) (hd : 1 < d) :
    0 ≤ five (d : ℚ)⁻¹ ∧ five (d : ℚ)⁻¹ ≤ 1 := by
  by_cases h : d < 26
  · exact initial ⟨d,h⟩ hd
  exact tail_bounds d (by exact_mod_cast le_of_not_gt h)

variable {A I : Type}

theorem five_sum (s t : Finset I) (f g : I → ℚ)
    (h : ∀ j : ℕ, j ≤ 5 → ∑ i ∈ s, (f i)^j = ∑ i ∈ t, (g i)^j) :
    ∑ i ∈ s, five (f i) = ∑ i ∈ t, five (g i) := by
  have linear := h 1 (by decide)
  simp only [pow_one] at linear
  simp only [five,show ∀ x : ℚ, x / 5940 = (5940:ℚ)⁻¹ * x by intro x; rw [div_eq_mul_inv,mul_comm],Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h 5 le_rfl,h 4 (by decide),h 3 (by decide),h 2 (by decide),linear]

variable [Fintype I] [DecidableEq I]

theorem five_determines (n : Fintype.card I ≤ 4298) : Determines I 5 := by
  apply certificate 5 five five_bounds _ five_sum
  have small : (Fintype.card I : ℚ) ≤ 4298 := by exact_mod_cast n
  rw [five_one]
  exact small.trans_lt (by norm_num)

theorem five_iff (p q : System A I) (n : Fintype.card I ≤ 4298) :
    (∀ ws, Joint.Short (Fintype.card I) 5 ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) :=
  reconstruction_iff p q 5 (by decide) (.inr (five_determines n))

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
