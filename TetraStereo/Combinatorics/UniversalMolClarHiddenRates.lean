module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TetraStereo.Combinatorics.UniversalMolClarHiddenLocal

@[expose] public section

/-! # Exponential tilting between two Bernoulli laws -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def tilt (p q : ℝ) := Real.log (p/q) - Real.log ((1-p)/(1-q))

def meet (p q : ℝ) := -Real.log ((1-p)/(1-q)) / tilt p q

def chord (p q t : ℝ) := t * Real.log (p/q) + (1-t) * Real.log ((1-p)/(1-q))

def factorAt (p t : ℝ) := Real.exp (chord p t t)

theorem tilt_pos (a : 0 < q) (e : q < p) (b : p < 1) : 0 < tilt p q := by
  have u := Real.log_pos ((one_lt_div a).mpr e)
  have v := Real.log_neg (div_pos (sub_pos.mpr b) (sub_pos.mpr (e.trans b)))
    ((div_lt_one (sub_pos.mpr (e.trans b))).mpr (by linarith))
  exact sub_pos.mpr (v.trans u)

theorem chord_neg (a : 0 < p) (b : p < 1) (c : 0 < q) (d : q < 1) (e : p ≠ q) :
    chord p q q < 0 := by
  have u := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos a c)
    (fun h => e ((div_eq_one_iff_eq c.ne').mp h))) c
  have v := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr b) (sub_pos.mpr d)))
    (sub_nonneg.mpr d.le)
  rw [mul_sub,mul_div_cancel₀ _ c.ne',mul_one] at u
  rw [mul_sub,mul_div_cancel₀ _ (sub_pos.mpr d).ne',mul_one] at v
  unfold chord
  linarith only [u,v]

theorem chord_anti (a : 0 < p) (b : p < 1) (c : 0 < q) (d : q < 1) (t : ℝ) :
    chord p q t = -chord q p t := by
  have u := sub_pos.mpr b
  have v := sub_pos.mpr d
  simp only [chord,Real.log_div a.ne' c.ne',Real.log_div c.ne' a.ne',
    Real.log_div u.ne' v.ne',Real.log_div v.ne' u.ne']
  ring

theorem tilt_anti (a : 0 < p) (b : p < 1) (c : 0 < q) (d : q < 1) :
    tilt p q = -tilt q p := by
  have u := sub_pos.mpr b
  have v := sub_pos.mpr d
  simp only [tilt,Real.log_div a.ne' c.ne',Real.log_div c.ne' a.ne',
    Real.log_div u.ne' v.ne',Real.log_div v.ne' u.ne']
  ring

theorem meet_inside (a : 0 < q) (e : q < p) (b : p < 1) :
    q < meet p q ∧ meet p q < p := by
  have g := tilt_pos a e b
  have l := chord_neg (a.trans e) b a (e.trans b) e.ne'
  have h := chord_neg a (e.trans b) (a.trans e) b e.ne
  rw [chord_anti a (e.trans b) (a.trans e) b] at h
  rw [meet,lt_div_iff₀ g,div_lt_iff₀ g]
  unfold tilt
  unfold chord at l h
  constructor <;> linarith only [l,h]

assert_kernel_only meet_inside

end Bin

end
end TetraStereo.Clar.Hidden
