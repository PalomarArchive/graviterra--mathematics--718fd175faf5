module

public import TetraStereo.Combinatorics.UniversalMolClarRanksMasks

@[expose] public section

/-! # Every required exact Y support is individually necessary

The measurement family may be any predicate on subsets. If it
selects a subset, all words with that exact Y support are measured.
No closure, symmetry or empty-set assumption is made.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {k r s : ℕ}

def ExceptAt (S : Finset (Fin k)) (w : Word (Fin k)) :=
  yset w ≠ S ∨ w = fun _ => one

theorem mask_pair (hk : 1 ≤ k) (S : Finset (Fin k)) : Pair S.card (ExceptAt S) := by
  by_cases empty : S = ∅
  · subst S
    rw [card_empty]
    exact missing_empty hk
  apply (missing_pair S empty).restrict
  rintro w (n|rfl)
  · exact n
  simp [yset,Ne.symm empty]

theorem exact_supports (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : r ≤ s)
    (F : Finset (Fin k) → Prop) :
    Logical (fun w => F (yset w)) (fun A => Budget A r s) ↔
      ∀ S, S.card ≤ width k r s → F S := by
  constructor
  · intro h S le
    by_contra n
    apply ((mask_pair hk S).two hr hs le).refutes (.inr rfl) keep_budget _ h
    exact fun w e => .inl (fun b => n (b ▸ e))
  · intro h i j A B a b lim agree
    exact (exact_y hk hr hs _).mpr le_rfl A B a b lim
      (fun w le => agree w (h _ le))

theorem exact_real_supports (hk : 1 ≤ k) (hr : 1 ≤ r)
    (F : Finset (Fin k) → Prop) :
    Logical (fun w => F (yset w)) (fun A => RealBudget A r) ↔
      ∀ S, S.card ≤ realWidth k r → F S := by
  constructor
  · intro h S le
    by_contra n
    rw [← width_real] at le
    apply ((mask_pair hk S).real hr le).refutes (.inr rfl) keep_real _ h
    exact fun w e => .inl (fun b => n (b ▸ e))
  · intro h i j A B a b lim agree
    exact (exact_real_y hk hr _).mpr le_rfl A B a b lim
      (fun w le => agree w (h _ le))

theorem exact_complex_supports (hk : 1 ≤ k) (hr : 1 ≤ r)
    (F : Finset (Fin k) → Prop) :
    Logical (fun w => F (yset w)) (fun A => RankAtMost A r) ↔
      ∀ S, S.card ≤ 1 + Nat.log 2 r → F S := by
  have e := exact_supports hk hr (show r ≤ 2*r by omega) F
  rw [width_double k hr] at e
  constructor
  · intro h S le
    exact e.mp (fun _ _ a b lim => h _ _ a b lim.1) S
      (le_min (by simpa using card_le_univ S) le)
  · intro h i j A B a b lim agree
    exact e.mpr (fun S le => h S ((le_min_iff.mp le).2)) A B a b (Budget.auto lim) agree

theorem one_omission (hk : 1 ≤ k) (hr : 1 ≤ r) (S : Finset (Fin k)) (ne : S ≠ ∅) :
    Logical (fun w => yset w ≠ S) (fun A => RankAtMost A r) ↔ r < 2^(S.card-1) := by
  have h := exact_complex_supports hk hr (fun T => T ≠ S)
  rw [h]
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
  constructor
  · intro e
    have n : 1 + Nat.log 2 r < S.card := lt_of_not_ge (fun le => e S le rfl)
    exact (rank_cut r).trans_le (Nat.pow_le_pow_right (by decide) (by unfold ordinary;omega))
  intro small T le eq
  subst T
  have b : 2^(S.card-1) ≤ r :=
    (Nat.pow_le_pow_right (by decide) (by omega : S.card-1 ≤ Nat.log 2 r)).trans
      (Nat.pow_log_le_self 2 (by omega))
  exact small.not_ge b

assert_kernel_only exact_supports
assert_kernel_only exact_real_supports
assert_kernel_only exact_complex_supports
assert_kernel_only one_omission
end
end TetraStereo.Clar.Quantum.Ranks
