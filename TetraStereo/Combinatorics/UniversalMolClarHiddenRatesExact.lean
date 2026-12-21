module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenArrow

@[expose] public section

/-! # The exact testing exponent strictly improves a one-copy total-variation estimate -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

def decayRate (r : Bool) := Bin.coefficient (high r false) (high r true)

def lowerRate (r : Bool) := Bin.lowerC (high r false) (high r true)

def upperRate (r : Bool) := Bin.upperC (high r false) (high r true)

theorem interior (r : Bool) :
    0 < high r true ∧ high r true < high r false ∧ high r false < 1 := by
  cases r <;> norm_num [high]

theorem rate_constants (r : Bool) :
    0 < decayRate r ∧ decayRate r < 1 ∧ 0 < lowerRate r ∧ 0 < upperRate r :=
  Bin.constants (interior r).1 (interior r).2.1 (interior r).2.2

theorem rate_chernoff (r : Bool) :
    (∀ s, decayRate r ≤ Bin.chernoff (high r false) (high r true) s) ∧
    ∃ s, 0 < s ∧ s < 1 ∧ Bin.chernoff (high r false) (high r true) s = decayRate r :=
  Bin.minimum (interior r).1 (interior r).2.1 (interior r).2.2

theorem branch_mass_eq (r : Bool) (n : ℕ) :
    branchMass r n = Bin.commonMass (high r false) (high r true) n := by
  rw [branchMass_binomial,Bin.commonMass]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  rfl

theorem branch_mass_bounds (r : Bool) (n : ℕ) :
    lowerRate r * decayRate r ^ n ≤ Bin.width n * branchMass r n ∧
    Bin.width n * branchMass r n ≤ upperRate r * decayRate r ^ n := by
  rw [branch_mass_eq]
  exact Bin.bounds (interior r).1 (interior r).2.1 (interior r).2.2 n

theorem decay_strict (r : Bool) : decayRate r < rate (paletteMode r) := by
  obtain ⟨x,y,z⟩ := interior r
  apply (Bin.shared_strict x y z _ (Bin.half_off r)).trans_eq
  rw [Bin.half_eq x y z]
  apply mul_left_cancel₀ (show Real.sqrt 240 ≠ 0 by positivity)
  rw [mul_add,←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity)]
  cases r
  · change _ = Real.sqrt 240 * xyzBase
    rw [xyzBase,mul_div_cancel₀ _ (by positivity)]
    norm_num [high]
    rw [show (49:ℝ) = 7^2 by norm_num,Real.sqrt_sq (by norm_num),add_comm]
  change _ = Real.sqrt 240 * binaryBase false
  rw [binaryBase,mul_div_cancel₀ _ (by positivity)]
  norm_num [high]
  rw [show (9:ℝ) = 3^2 by norm_num,show (121:ℝ) = 11^2 by norm_num,
    Real.sqrt_sq (by norm_num),Real.sqrt_sq (by norm_num)]
  norm_num

assert_kernel_only rate_chernoff
assert_kernel_only branch_mass_bounds
assert_kernel_only decay_strict

end
end TetraStereo.Clar.Hidden
