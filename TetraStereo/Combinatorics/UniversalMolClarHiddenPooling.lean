module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenChernoff

@[expose] public section

/-! # The Bernoulli Chernoff curve in tilted coordinates -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def sharedRate (p q s : ℝ) :=
  Real.exp (s * Real.log p + (1-s) * Real.log q) +
  Real.exp (s * Real.log (1-p) + (1-s) * Real.log (1-q))

def slope (p q s : ℝ) := s * tilt p (meet p q) + (1-s) * tilt q (meet p q)

def mixExp (t z : ℝ) := t * Real.exp ((1-t)*z) + (1-t)*Real.exp (-t*z)

private theorem exponents (a : 0 < q) (e : q < p) (b : p < 1) (s : ℝ) :
    s * Real.log p + (1-s) * Real.log q =
      Real.log (meet p q) + chord p (meet p q) (meet p q) + (1-meet p q) * slope p q s ∧
    s * Real.log (1-p) + (1-s) * Real.log (1-q) =
      Real.log (1-meet p q) + chord p (meet p q) (meet p q) + (-meet p q) * slope p q s := by
  have g := meet_inside a e b
  have c := a.trans g.1
  have d := g.2.trans b
  have f := Real.exp_injective (meet_factor a e b)
  change chord p (meet p q) (meet p q) = chord q (meet p q) (meet p q) at f
  simp only [slope,tilt,chord,Real.log_div (a.trans e).ne' c.ne',Real.log_div a.ne' c.ne',
    Real.log_div (sub_pos.mpr b).ne' (sub_pos.mpr d).ne',
    Real.log_div (sub_pos.mpr (e.trans b)).ne' (sub_pos.mpr d).ne'] at f ⊢
  constructor <;> linarith only [f,congrArg (s * ·) f]

theorem shared_eq (a : 0 < q) (e : q < p) (b : p < 1) (s : ℝ) :
    sharedRate p q s = coefficient p q * mixExp (meet p q) (slope p q s) := by
  have g := meet_inside a e b
  have u := exponents a e b s
  rw [sharedRate,u.1,u.2,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add,
    Real.exp_log (a.trans g.1),Real.exp_log (sub_pos.mpr (g.2.trans b)),coefficient,factorAt,mixExp]
  ring

theorem mixture_ge (u : 0 < t) (v : t < 1) (z : ℝ) : 1 ≤ mixExp t z := by
  unfold mixExp
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1-t)*z)) u.le
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t*z)) (sub_nonneg.mpr v.le)
  linarith only [a,b]

assert_kernel_only shared_eq

end Bin

end
end TetraStereo.Clar.Hidden
