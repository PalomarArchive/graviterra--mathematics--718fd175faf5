module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortDescent
public import TetraStereo.Combinatorics.UniversalMolPortGap

@[expose] public section

/-!
# Five returns per test through 8597 states

A polynomial optimal for reciprocal frequencies alone leaves open
a count difference of one. Any such discrepancy requires an orbit
of size two. Restricting to an index-two subgroup preserves parity.
This supplies the extra information that the moment bound lacks.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} [Fintype I] [DecidableEq I]

theorem five_sufficient (n : Fintype.card I ≤ 8597) : PartialSufficient I 5 := by
  apply FullCriterion.sufficient _ (by decide)
  exact parity_descent 5 fun _ _ _ p q h => five_gap p q n h

theorem five_bounded (p q : System A I) (n : Fintype.card I ≤ 8597) :
    (∀ ws, Joint.Short (Fintype.card I) 5 ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) :=
  (five_sufficient n).bounded p q

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
