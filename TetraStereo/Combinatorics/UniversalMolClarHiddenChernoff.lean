module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenKernel

@[expose] public section

/-! # Sharp two-sided finite bounds for the overlap of two binomial distributions -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def coefficient (p q : ℝ) := factorAt p (meet p q)

def lowerC (p q : ℝ) := lowerK (tilt p (meet p q)) (tilt (meet p q) q)

def upperC (p q : ℝ) :=
  upperK (meet p q) (tilt p (meet p q)) (tilt (meet p q) q)

def commonMass (p q : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), min (mass p n i) (mass q n i)

theorem common_formula (a : 0 < q) (e : q < p) (b : p < 1) (n : ℕ) :
    commonMass p q n =
      coefficient p q ^ n * near (meet p q) (tilt p (meet p q)) (tilt (meet p q) q) n := by
  have g := meet_inside a e b
  have c := a.trans g.1
  have d := g.2.trans b
  rw [commonMass,near,avg,mul_sum]
  refine sum_congr rfl fun j h => ?_
  have w := Nat.le_of_lt_succ (mem_range.mp h)
  rw [mass_tilt (a.trans e) b c d w,mass_tilt a (e.trans b) c d w,
    ←meet_factor a e b,tilt_anti a (e.trans b) c d,coefficient,
    decay,neg_mul,←mul_neg,←mul_assoc]
  have pos := pow_pos (factor_pos p (meet p q)) n
  rw [mul_min_of_nonneg _ _ (mul_nonneg pos.le (mass_nn c.le d.le n j))]

theorem bounds (a : 0 < q) (e : q < p) (b : p < 1) (n : ℕ) :
    lowerC p q * coefficient p q ^ n ≤ width n * commonMass p q n ∧
    width n * commonMass p q n ≤ upperC p q * coefficient p q ^ n := by
  have g := meet_inside a e b
  have c := a.trans g.1
  have d := g.2.trans b
  have p₀ := tilt_pos c g.2 b
  have q₀ := tilt_pos a g.1 d
  have m := pow_pos (factor_pos p (meet p q)) n
  rw [common_formula a e b n,mul_comm (coefficient _ _ ^ n),←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (near_lower c d p₀ q₀ n) m.le,
    mul_le_mul_of_nonneg_right (near_upper c d p₀ q₀ n) m.le⟩

theorem constants (a : 0 < q) (e : q < p) (b : p < 1) :
    0 < coefficient p q ∧ coefficient p q < 1 ∧ 0 < lowerC p q ∧ 0 < upperC p q := by
  have g := meet_inside a e b
  have c := a.trans g.1
  have d := g.2.trans b
  exact ⟨factor_pos _ _,factor_lt a e b,lowerK_pos _ _,
    upperK_pos c d (tilt_pos c g.2 b) (tilt_pos a g.1 d)⟩

assert_kernel_only bounds
assert_kernel_only constants

end Bin

end
end TetraStereo.Clar.Hidden
