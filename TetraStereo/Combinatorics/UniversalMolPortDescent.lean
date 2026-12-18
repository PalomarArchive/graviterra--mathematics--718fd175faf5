module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortFull
public import TetraStereo.Combinatorics.UniversalMolPortParity

@[expose] public section

/-!
# Descending to a smaller group when a discrepancy has odd parity

Suppose every disagreement forces both a parity change and an index
two subgroup. Restricting to that subgroup preserves the observations
and preserves the two parities. Strict descent by group order therefore
rules out any disagreement.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {I : Type} [Fintype I] [DecidableEq I]

theorem parity_descent (k : ℕ)
    (split : ∀ (G : Type) [Group G] [Fintype G] (p q : G →* Equiv.Perm I),
      MatchThrough p q k → SameMark p q ∨
        ((∃ K : Subgroup G, K.index = 2) ∧
         fixedCount p Finset.univ % 2 ≠ fixedCount q Finset.univ % 2)) :
    FullCriterion I k := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (G : Type) [Group G] [Fintype G] (p q : G →* Equiv.Perm I),
      Nat.card G < n → MatchThrough p q k → SameMark p q from
    fun G _ _ p q h => aux _ G p q (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro G _ _ p q size obs
    rcases split G p q obs with done | ⟨⟨K,index⟩,odd⟩
    · exact done
    have small : Nat.card K < n := by
      have pos : 0 < Nat.card K := Nat.card_pos
      have mult := K.card_mul_index
      rw [index] at mult
      omega
    have equal := ih K _ _ small (obs.restrict K)
    apply (odd _).elim
    rw [← fixed_parity p _ (fun _ _ _ => Finset.mem_univ _) K index,
        ← fixed_parity q _ (fun _ _ _ => Finset.mem_univ _) K index]
    exact congrArg (· % 2) equal

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
