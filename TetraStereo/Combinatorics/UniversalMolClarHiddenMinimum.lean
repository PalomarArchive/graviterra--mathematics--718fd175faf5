module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TetraStereo.Combinatorics.UniversalMolClarHiddenPooling

@[expose] public section

/-! # Attainment of the Chernoff coefficient at the unique zero slope -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

theorem strict_mix (u : 0 < t) (v : t < 1) {z : ℝ} (h : z ≠ 0) : 1 < mixExp t z := by
  unfold mixExp
  have a := mul_lt_mul_of_pos_left (Real.add_one_lt_exp
    (mul_ne_zero (sub_pos.mpr v).ne' h)) u
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t*z)) (sub_nonneg.mpr v.le)
  linarith only [a,b]

theorem shared_min (a : 0 < q) (e : q < p) (b : p < 1) (s : ℝ) :
    coefficient p q ≤ sharedRate p q s := by
  have g := meet_inside a e b
  rw [shared_eq a e b]
  exact le_mul_of_one_le_right (factor_pos _ _).le (mixture_ge (a.trans g.1) (g.2.trans b) _)

theorem shared_strict (a : 0 < q) (e : q < p) (b : p < 1) (s : ℝ) (h : slope p q s ≠ 0) :
    coefficient p q < sharedRate p q s := by
  have g := meet_inside a e b
  rw [shared_eq a e b]
  exact lt_mul_of_one_lt_right (factor_pos _ _) (strict_mix (a.trans g.1) (g.2.trans b) h)

theorem minimizer (a : 0 < q) (e : q < p) (b : p < 1) :
    ∃ s, 0 < s ∧ s < 1 ∧ sharedRate p q s = coefficient p q := by
  have g := meet_inside a e b
  have u := tilt_pos (a.trans g.1) g.2 b
  have v : tilt q (meet p q) < 0 := by
    rw [tilt_anti a (e.trans b) (a.trans g.1) (g.2.trans b)]
    exact neg_lt_zero.mpr (tilt_pos a g.1 (g.2.trans b))
  let x := tilt p (meet p q)
  let y := tilt q (meet p q)
  let s := -y/(x-y)
  have d : 0 < x-y := sub_pos.mpr (v.trans u)
  refine ⟨s,div_pos (neg_pos.mpr v) d,(div_lt_one d).mpr (by unfold x; linarith),?_⟩
  have h : slope p q s = 0 := by
    change s*x+(1-s)*y = 0
    have r : s*(x-y) = -y := div_mul_cancel₀ _ d.ne'
    linarith only [r]
  rw [shared_eq a e b,h]
  simp [mixExp]

def chernoff (p q s : ℝ) :=
  p^s * q^(1-s) + (1-p)^s * (1-q)^(1-s)

theorem chernoff_eq (a : 0 < q) (e : q < p) (b : p < 1) (s : ℝ) :
    chernoff p q s = sharedRate p q s := by
  simp only [chernoff,Real.rpow_def_of_pos a,Real.rpow_def_of_pos (a.trans e),
    Real.rpow_def_of_pos (sub_pos.mpr b),Real.rpow_def_of_pos (sub_pos.mpr (e.trans b)),
    sharedRate,Real.exp_add,mul_comm]

theorem minimum (a : 0 < q) (e : q < p) (b : p < 1) :
    (∀ s, coefficient p q ≤ chernoff p q s) ∧
      ∃ s, 0 < s ∧ s < 1 ∧ chernoff p q s = coefficient p q := by
  simpa only [chernoff_eq a e b] using And.intro (shared_min a e b) (minimizer a e b)

assert_kernel_only minimum

end Bin

end
end TetraStereo.Clar.Hidden
