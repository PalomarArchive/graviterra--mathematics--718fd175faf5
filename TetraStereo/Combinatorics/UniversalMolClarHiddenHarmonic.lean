module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSwing

@[expose] public section

/-! # Positivity of the conditional second harmonic despite the complex Pauli axis -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri} {r : Bool} {z : Site → Bool}

def second (F : Site → Bool → Bra) (z : Site → Bool) :=
  swing (block F false z) (block F true z)

private theorem harmonic {u v w x y : ℝ}
    (a : Real.sqrt 240 * u = 7/8) (b : Real.sqrt 240 * v = -2*w)
    (c : w^2 = 1/16) (e : 13/160 * x = u^2-v^2) (f : 13/160 * y = 2*u*v) :
    0 ≤ x ∧ y = (-7/39) * w := by
  have g := congrArg (· ^ 2) a
  have h := congrArg (· ^ 2) b
  have m := congrArg₂ (· * ·) a b
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at g h
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num)] at m
  constructor <;> linarith only [g,h,m,c,e,f]

theorem Hinge.high_second (h : Hinge false F) (a : commonFlag false z = true) :
    0 ≤ (second F z).re ∧ (second F z).im = (-7/39) * (bridge F z).im := by
  have p := parts (F:=F) z
  have q : 13/160 * (second F z).re = (Affinity.cross F z).re^2 - (Affinity.cross F z).im^2 ∧
      13/160 * (second F z).im = 2 * (Affinity.cross F z).re * (Affinity.cross F z).im := by
    have m : Complex.normSq (block F false z) = 13/160 := by
      change law F false z = _
      rw [h.label,h.alive a,a]
      norm_num [ratioAt,peak]
    rw [←m]
    exact swing_parts _ _
  apply harmonic (w := (bridge F z).im) _ p.2 _ q.1 q.2
  · rw [p.1,(h.on a).1,(h.on a).2]
    norm_num [linkWeight]
  rw [←h.diagonal,h.exact a]
  norm_num [gainAt]

theorem straight_second (u : (bridge F z).im = 0) : (Affinity.cross F z).im = 0 := by
  have d : Real.sqrt 240 * (Affinity.cross F z).im = -2 * (bridge F z).im := (parts z).2
  rw [u,mul_zero] at d
  exact (mul_eq_zero.mp d).resolve_left (by positivity)

theorem Hinge.second (h : Hinge r F) (z : Site → Bool) :
    0 ≤ (Hidden.second F z).re ∧ (Hidden.second F z).im = (-7/39) * (bridge F z).im := by
  by_cases m : (bridge F z).im = 0
  · rw [m,mul_zero]
    exact swing_real _ _ (straight_second m)
  cases r
  · apply h.high_second
    cases a : commonFlag false z
    · exact False.elim (m (by rw [h.off a];rfl))
    rfl
  exact False.elim (m (real_straight (h.real rfl) z))

assert_kernel_only Hinge.second

end
end TetraStereo.Clar.Hidden
