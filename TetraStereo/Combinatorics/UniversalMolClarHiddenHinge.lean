module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenPaired

@[expose] public section

/-! # Full support and phase constraints at a paired-color hexagon -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri} {r : Bool} {z : Site → Bool}

structure Hinge (r : Bool) (F : Site → Bool → Bra) : Prop where
  palette : Palette F (band r)
  bright : Bright F (band r)
  real : r = true → RealRows F
  indexed : r = false → Indexed F (band r)

def gainAt (r : Bool) : ℝ := if r then 1/2 else 1/4

def linkWeight (r : Bool) : ℝ := if r then 1/4 else 1/8

theorem Hinge.off (h : Hinge r F) (a : commonFlag r z = false) : bridge F z = 0 := by
  have e : ¬ commonFlag r z = true := by simp [a]
  rw [common_flag h.bright] at e
  simp only [not_and_or,not_not] at e
  rcases e with u|u <;> simp [bridge,u]

theorem Hinge.on (h : Hinge r F) (a : commonFlag r z = true) :
    Complex.normSq (term F false z) = 1 ∧ Complex.normSq (term F true z) = linkWeight r := by
  obtain ⟨u,v⟩ := (common_flag h.bright z).mp a
  rw [level_nonzero h.palette _ _ u,level_nonzero h.palette _ _ v,level,level,
    (band_hits r).1,(band_hits r).2]
  cases r <;> norm_num [linkWeight]

theorem Hinge.diagonal (h : Hinge false F) (z : Site → Bool) :
    (bridge F z).re^2 = (bridge F z).im^2 := by
  have v := h.indexed rfl
  have m := (v.term_phase z false).conj.mul (v.term_phase z true)
  change Phase _ (bridge F z) at m
  unfold Phase at m
  rw [Affinity.balance,Affinity.balance,(band_hits false).1,(band_hits false).2] at m
  simp only [Bool.false_eq_true,ite_false] at m
  split at m
  · omega
  rcases m with e|e <;> simp [e]

theorem Hinge.real_sq (h : Hinge r F) (a : commonFlag r z = true) :
    (bridge F z).re^2 = (gainAt r)^2 := by
  have j := bridge_sq F z
  rw [(h.on a).1,(h.on a).2] at j
  cases r
  · norm_num [linkWeight,gainAt] at j ⊢
    linarith only [j,h.diagonal z]
  rw [show (bridge F z).im = 0 from real_straight (h.real rfl) z] at j
  norm_num [linkWeight,gainAt] at j ⊢
  exact j

theorem Hinge.bound (h : Hinge r F) (z : Site → Bool) :
    (bridge F z).re ≤ (commonFlag r z).toNat * gainAt r := by
  cases u : commonFlag r z
  · simp [h.off u]
  simp only [Bool.toNat_true,Nat.cast_one,one_mul]
  apply le_of_sq_le_sq (h.real_sq u).le
  cases r <;> norm_num [gainAt]

assert_kernel_only Hinge.bound

end
end TetraStereo.Clar.Hidden
