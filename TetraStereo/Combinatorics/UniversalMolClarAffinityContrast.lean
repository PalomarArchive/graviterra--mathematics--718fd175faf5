module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityLoss

@[expose] public section

/-! # Quantitative overlap loss from a pair marginal -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def tilt (adj : Bool) : ℝ := if adj then 7/15 else -1/15

def factor (balanced adj : Bool) : ℝ :=
  if balanced then (if adj then 225/2 else 225/8) else (if adj then 165 else 30)

theorem factor_ge (b adj : Bool) : 0 ≤ factor b adj := by
  cases b <;> cases adj <;> norm_num [factor]

def slope (balanced adj : Bool) : ℝ := if balanced then tilt adj else 0

theorem basic_contrast {p q w x : ℝ} (adj : Bool) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : 0 ≤ w) (a : p = w * (1 + rate adj false * x))
    (b : q = w * (1 + rate adj true * x)) :
    w * x ^ 2 ≤ factor true adj * (1 + tilt adj * x) * loss p q := by
  rcases hw.eq_or_lt with h|h
  · rw [←h] at a b
    simp only [zero_mul] at a b
    simp [a,b,←h,loss]
  have c := contrast hp hq
  apply le_of_mul_le_mul_left _ h
  generalize loss p q = d at *
  rw [a,b] at c
  cases adj <;> norm_num [rate,factor,tilt] at c ⊢ <;> nlinarith only [c]

theorem uniform_contrast {p q w x : ℝ} (adj balanced : Bool)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) (low : -1 ≤ x) (high : x ≤ 1)
    (a : p = w * (1 + rate adj false * x)) (b : q = w * (1 + rate adj true * x)) :
    w * x ^ 2 - slope balanced adj * (w * x ^ 3) ≤ factor balanced adj * loss p q := by
  have c := basic_contrast adj hp hq hw a b
  have d := loss_ge hp hq
  cases balanced
  · have e : factor true adj * (1 + tilt adj * x) ≤ factor false adj := by
      cases adj <;> norm_num [factor,tilt] <;> linarith
    simpa [slope] using c.trans (mul_le_mul_of_nonneg_right e d)
  have l : 0 ≤ 1 - tilt adj * x := by
    cases adj <;> norm_num [tilt] <;> linarith
  have m := mul_le_mul_of_nonneg_left c l
  have n := mul_nonneg (mul_nonneg (factor_ge true adj) d) (sq_nonneg (tilt adj * x))
  simp only [slope,ite_true]
  nlinarith only [m,n]

assert_kernel_only uniform_contrast

end
end TetraStereo.Clar.Affinity
