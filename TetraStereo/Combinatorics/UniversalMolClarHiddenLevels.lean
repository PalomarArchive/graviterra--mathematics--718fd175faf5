module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSeparator

@[expose] public section

/-! # Relative phase and magnitude bounds for unbalanced Pauli hexagons -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

def bridge (F : Site → Bool → Bra) (z : Site → Bool) :=
  conj (term F false z) * term F true z

def strength (F : Site → Bool → Bra) (z : Site → Bool) :=
  Complex.normSq (term F false z) + Complex.normSq (term F true z)

theorem bridge_sq (F : Site → Bool → Bra) (z : Site → Bool) :
    (bridge F z).re ^ 2 + (bridge F z).im ^ 2 =
      Complex.normSq (term F false z) * Complex.normSq (term F true z) := by
  have e : Complex.normSq (bridge F z) = Complex.normSq (term F false z) *
      Complex.normSq (term F true z) := by rw [bridge,Complex.normSq_mul,Complex.normSq_conj]
  rw [←e,Complex.normSq_apply,sq,sq]

theorem bridge_total (f : ∀ i, Frame (F i)) :
    ∑ z, bridge F z = 2 := total_cross f (by decide : false ≠ true)

theorem levels (F : Site → Bool → Bra) (z : Site → Bool) :
    law F false z = (strength F z + 2 * (bridge F z).re)/20 ∧
    law F true z = (strength F z - 2 * (bridge F z).re)/12 := by
  simp only [law,block,ite_true,Bool.false_eq_true,ite_false,Complex.normSq_mul,scale_norm,den,
    strength,bridge]
  simp [Complex.normSq_apply]
  constructor <;> ring

theorem sharp_phase (p : Indexed F C) (z : Site → Bool)
    (h : (bridge F z).re ≠ 0) : (bridge F z).im^2 ≤ (bridge F z).re^2 := by
  have a := (p.term_phase z false).conj.mul (p.term_phase z true)
  change Phase _ (bridge F z) at a
  unfold Phase at a
  split at a
  · rw [a.resolve_left h]
    exact (by simpa using sq_nonneg (bridge F z).re)
  rcases a with b|b <;> simp [b]

theorem loose (p : Palette F C) (z : Site → Bool) (s t : Bool)
    (u : term F s z ≠ 0) (v : term F t z ≠ 0) :
    Complex.normSq (term F s z) ≤ 8 * Complex.normSq (term F t z) := by
  rw [level_nonzero p _ _ u,level_nonzero p _ _ v,level,level]
  have m := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hits_le C s)
  have j : 1 ≤ (2:ℝ)^(hits C t) := one_le_pow₀ (by norm_num)
  linarith only [m,j]

theorem tight (p : Palette F C) (g : ∀ i, C i ≠ 2) (z : Site → Bool) (s t : Bool)
    (u : term F s z ≠ 0) (v : term F t z ≠ 0) :
    Complex.normSq (term F s z) ≤ 4 * Complex.normSq (term F t z) := by
  rw [level_nonzero p _ _ u,level_nonzero p _ _ v]
  simpa [Affinity.multiplier] using ratio g false (by simp) s t

end
end TetraStereo.Clar.Hidden
