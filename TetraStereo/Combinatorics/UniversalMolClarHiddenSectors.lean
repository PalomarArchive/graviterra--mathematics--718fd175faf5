module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenLevels

@[expose] public section

/-! # Forbidden intervals in the likelihood ratios of all Pauli masks -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

private theorem live {z : Site → Bool} (h : 0 < (bridge F z).re) :
    term F false z ≠ 0 ∧ term F true z ≠ 0 :=
  ⟨fun u => h.ne' (by simp [bridge,u]),fun v => h.ne' (by simp [bridge,v])⟩

theorem separated_xyz (p : Palette F C) (q : Indexed F C) :
    Separated false (law F false) (law F true) := by
  intro z
  rw [(levels F z).1,(levels F z).2]
  rcases le_or_gt (bridge F z).re 0 with h|h
  · left; linarith only [h]
  right
  obtain ⟨a,b⟩ := live h
  have j := mul_nonneg (sub_nonneg.mpr (loose p z _ _ a b)) (sub_nonneg.mpr (loose p z _ _ b a))
  have k : 2 * strength F z ≤ 9 * (bridge F z).re := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold strength
    linarith only [j,bridge_sq F z,sharp_phase q z h.ne']
  norm_num [peak]
  linarith only [k]

theorem separated_xz (p : Palette F C) (g : ∀ i, C i ≠ 2) (q : RealRows F) :
    Separated true (law F false) (law F true) := by
  intro z
  rw [(levels F z).1,(levels F z).2]
  rcases le_or_gt (bridge F z).re 0 with h|h
  · left; linarith only [h]
  right
  obtain ⟨a,b⟩ := live h
  have j := mul_nonneg (sub_nonneg.mpr (tight p g z _ _ a b)) (sub_nonneg.mpr (tight p g z _ _ b a))
  have e := bridge_sq F z
  rw [show (bridge F z).im = 0 from real_straight q z] at e
  have k : 2 * strength F z ≤ 5 * (bridge F z).re := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold strength
    linarith only [j,e]
  norm_num [peak]
  linarith only [k]

theorem law_dist (f : ∀ i, Frame (F i)) (b : Bool) : Distribution (law F b) :=
  ⟨fun _ => Complex.normSq_nonneg _,law_total f b⟩

assert_kernel_only separated_xyz
assert_kernel_only separated_xz

end
end TetraStereo.Clar.Hidden
