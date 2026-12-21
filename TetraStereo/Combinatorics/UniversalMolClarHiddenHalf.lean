module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenMinimum

@[expose] public section

/-! # The square-root affinity sits strictly above the minimum off center -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

theorem half_poly (a : 0 < q) (e : q < p) (b : p < 1)
    (u : slope p q (1/2) = 0) :
    p*q * (1-meet p q)^2 = (1-p)*(1-q) * (meet p q)^2 := by
  have g := meet_inside a e b
  have c := a.trans g.1
  have d := sub_pos.mpr (g.2.trans b)
  let x := meet p q
  have r : Real.log (p/x) + Real.log (q/x) =
      Real.log ((1-p)/(1-x)) + Real.log ((1-q)/(1-x)) := by
    unfold slope tilt at u
    unfold x
    linarith only [u]
  have k := div_pos (a.trans e) c
  have l := div_pos a c
  have m := div_pos (sub_pos.mpr b) d
  have f := div_pos (sub_pos.mpr (e.trans b)) d
  rw [←Real.log_mul k.ne' l.ne',←Real.log_mul m.ne' f.ne'] at r
  have s := congrArg Real.exp r
  rw [Real.exp_log (mul_pos k l),Real.exp_log (mul_pos m f)] at s
  field_simp at s
  linarith only [s]

private theorem root_at_half (a : 0 < p) (b : 0 < q) :
    Real.exp ((1/2)*Real.log p + (1-1/2)*Real.log q) = Real.sqrt (p*q) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (mul_pos a b).le,sq,←Real.exp_add]
  rw [show (1/2)*Real.log p + (1-1/2)*Real.log q +
    (1/2*Real.log p + (1-1/2)*Real.log q) = Real.log p + Real.log q by ring]
  rw [Real.exp_add,Real.exp_log a,Real.exp_log b]

theorem half_eq (a : 0 < q) (e : q < p) (b : p < 1) :
    sharedRate p q (1/2) = Real.sqrt (p*q) + Real.sqrt ((1-p)*(1-q)) := by
  rw [sharedRate,root_at_half (a.trans e) a,root_at_half (sub_pos.mpr b) (sub_pos.mpr (e.trans b))]

theorem slope_sign (a : 0 < q) (e : q < p) (b : p < 1) (t : ℝ) :
    chord p q t = (t-meet p q)*tilt p q := by
  rw [sub_mul,meet,div_mul_cancel₀ _ (tilt_pos a e b).ne']
  unfold chord tilt
  ring

assert_kernel_only half_poly
assert_kernel_only half_eq

end Bin

end
end TetraStereo.Clar.Hidden
