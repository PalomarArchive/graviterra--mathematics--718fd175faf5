module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointBound
public import Mathlib.Algebra.Group.End
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Exact multiplicities of whole response profiles

A finite population may face infinitely many tests. Joint success counts
determine the multiplicity of each complete pattern, since every sample
outside that pattern can be ruled out by one contrary test. For permutation
actions these patterns are the exact point stabilizers.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
open scoped Classical

section
variable {I J W : Type*}

/-- Recover a finite pattern containing both positive and negative answers. -/
theorem finite_profile (s : Finset I) (t : Finset J) (a : W → I → Bool) (b : W → J → Bool)
    (h : ∀ ws, hits s a ws = hits t b ws) (P : W → Prop) (ws : List W) :
    (s.filter fun i => ∀ w ∈ ws, a w i = true ↔ P w).card =
      (t.filter fun j => ∀ w ∈ ws, b w j = true ↔ P w).card := by
  induction ws generalizing s t with
  | nil => simpa using h []
  | cons w ws ih =>
    by_cases hw : P w
    · have pos : ∀ xs, hits (s.filter (a w ·)) a xs = hits (t.filter (b w ·)) b xs := by
        intro xs
        rw [← hits_cons, ← hits_cons]
        exact h _
      simpa [Finset.filter_filter, hw] using ih _ _ pos
    · have neg : ∀ xs, hits (s.filter fun i => ¬ a w i = true) a xs =
          hits (t.filter fun j => ¬ b w j = true) b xs := by
        intro xs
        have e := hits_split s a w xs
        rw [h (w :: xs), h xs] at e
        exact Nat.add_left_cancel (e.trans (hits_split t b w xs).symm)
      simpa [Finset.filter_filter, hw] using ih _ _ neg

/-- A matching sample contributes an empty list. A nonmatch contributes
one witness, so this construction also works for an empty test type. -/
private theorem enough [Fintype I] (a : W → I → Bool) (P : W → Prop) :
    ∃ ws : List W, ∀ i, (∀ w ∈ ws, a w i = true ↔ P w) → ∀ w, a w i = true ↔ P w := by
  have localTest (i : I) : ∃ ws : List W,
      (∀ w ∈ ws, a w i = true ↔ P w) → ∀ w, a w i = true ↔ P w := by
    by_cases yes : ∀ w, a w i = true ↔ P w
    · exact ⟨[], fun _ => yes⟩
    obtain ⟨w,no⟩ := not_forall.mp yes
    exact ⟨[w], fun h => (no (h w (by simp))).elim⟩
  choose ws cover using localTest
  refine ⟨Finset.univ.toList.flatMap ws, fun i h => cover i (fun w hw => ?_)⟩
  exact h w (List.mem_flatMap.mpr ⟨i, by simp, hw⟩)

theorem profile_counts [Fintype I] [Fintype J] (a : W → I → Bool) (b : W → J → Bool)
    (h : ∀ ws, hits Finset.univ a ws = hits Finset.univ b ws) (P : W → Prop) :
    Nat.card {i : I // ∀ w, a w i = true ↔ P w} =
      Nat.card {j : J // ∀ w, b w j = true ↔ P w} := by
  obtain ⟨s,hs⟩ := enough a P
  obtain ⟨t,ht⟩ := enough b P
  have left (i : I) : (∀ w ∈ s ++ t, a w i = true ↔ P w) ↔ ∀ w, a w i = true ↔ P w :=
    ⟨fun e => hs i fun w hw => e w (List.mem_append_left t hw), fun e w _ => e w⟩
  have right (j : J) : (∀ w ∈ s ++ t, b w j = true ↔ P w) ↔ ∀ w, b w j = true ↔ P w :=
    ⟨fun e => ht j fun w hw => e w (List.mem_append_right s hw), fun e w _ => e w⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, left, right] using
    finite_profile _ _ a b h P (s ++ t)

end
variable {I G : Type} [Fintype I] [DecidableEq I] [Group G]

def fixes (p : G →* Equiv.Perm I) (g : G) (i : I) : Bool := decide (p g i = i)

theorem profiles (p q : G →* Equiv.Perm I)
    (h : ∀ ws : List G, hits Finset.univ (fixes p) ws = hits Finset.univ (fixes q) ws)
    (P : G → Prop) :
    Nat.card {i : I // ∀ g, p g i = i ↔ P g} =
      Nat.card {j : I // ∀ g, q g j = j ↔ P g} := by
  simpa only [fixes, decide_eq_true_eq] using profile_counts (fixes p) (fixes q) h P

theorem profiles_bounded (p q : G →* Equiv.Perm I) (k : ℕ)
    (small : Fintype.card I < 2^k)
    (h : ∀ ws : List G, ws.length ≤ k →
      hits Finset.univ (fixes p) ws = hits Finset.univ (fixes q) ws) (P : G → Prop) :
    Nat.card {i : I // ∀ g, p g i = i ↔ P g} =
      Nat.card {j : I // ∀ g, q g j = j ↔ P g} :=
  profiles p q (extend _ _ _ _ k (by simpa using small) h) P

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
