module

public import TetraStereo.Combinatorics.UniversalMolClarRanksQudits

@[expose] public section

/-! # Exact skew-support criteria in all finite local dimensions

Local dimensions may vary from site to site. A family may omit any
combination of exact supports. Strict completeness requires every
support through the stated width, regardless of larger supports.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {k r s : ℕ} {F : Finset (Fin k) → Prop}
  (G : Fin k → Type*) [∀ j, Fintype (G j)] [∀ j, Nontrivial (G j)]

theorem exact_levels (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : r ≤ s) (F : Finset (Fin k) → Prop) :
    LevelTests G F (fun A => Budget A r s) ↔ ∀ S, S.card ≤ width k r s → F S := by
  constructor
  · intro h
    exact (exact_supports hk hr hs F).mp
      (level_restrict h (fun _ f lim => Budget.encoded lim (product_real (include_real f))))
  intro cover i j A B _ _ lim h
  exact levels_upper lim (by rw [Fintype.card_fin];exact cover) h

theorem exact_real_levels (hk : 1 ≤ k) (hr : 1 ≤ r) (F : Finset (Fin k) → Prop) :
    LevelTests G F (fun A => RealBudget A r) ↔ ∀ S, S.card ≤ realWidth k r → F S := by
  constructor
  · intro h
    exact (exact_real_supports hk hr F).mp
      (level_restrict h (fun _ f lim => RealBudget.encoded lim (product_real (include_real f))))
  intro cover i j A B _ _ lim h
  exact levels_upper lim.both (by rw [Fintype.card_fin,width_real];exact cover) h

theorem exact_complex_levels (hk : 1 ≤ k) (hr : 1 ≤ r) (F : Finset (Fin k) → Prop) :
    LevelTests G F (fun A => RankAtMost A r) ↔ ∀ S, S.card ≤ 1 + Nat.log 2 r → F S := by
  constructor
  · intro h
    exact (exact_complex_supports hk hr F).mp
      (level_restrict h (fun _ _ lim => rank_encode _ lim))
  intro cover i j A B _ _ lim h
  apply levels_upper (Budget.auto lim) _ h
  rw [Fintype.card_fin,width_double k hr]
  exact fun S le => cover S (le_min_iff.mp le).2

theorem least_missing {S : Finset (Fin k)} (hk : 1 ≤ k) (hr : 1 ≤ r) (z : F ∅)
    (notin : ¬F S) (earlier : ∀ T, T.card < S.card → F T) :
    LevelTests G F (fun A => RankAtMost A r) ↔ r < 2^(S.card-1) := by
  have n : S ≠ ∅ := fun e => notin (e.symm ▸ z)
  rw [exact_complex_levels G hk hr,← one_omission hk hr S n,
    exact_complex_supports hk hr (fun T => T ≠ S)]
  constructor
  · intro h _ le eq
    exact notin (eq ▸ h _ le)
  intro h T le
  exact earlier T (lt_of_not_ge fun large => h S (large.trans le) rfl)

theorem exact_level_count (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : r ≤ s) (m : ℕ) :
    LevelTests G (fun S => S.card ≤ m) (fun A => Budget A r s) ↔ width k r s ≤ m := by
  rw [exact_levels G hk hr hs]
  constructor
  · intro h
    have le : width k r s ≤ (univ : Finset (Fin k)).card :=
      by rw [card_univ,Fintype.card_fin];exact min_le_left _ _
    obtain ⟨S,_,e⟩ := exists_subset_card_eq le
    exact e.symm.trans_le (h S e.le)
  exact fun e _ le => le.trans e

theorem exact_real_level_count (hk : 1 ≤ k) (hr : 1 ≤ r) (m : ℕ) :
    LevelTests G (fun S => S.card ≤ m) (fun A => RealBudget A r) ↔ realWidth k r ≤ m := by
  rw [exact_real_levels G hk hr,← width_real,← exact_level_count G hk hr le_rfl,
    exact_levels G hk hr le_rfl]

assert_kernel_only exact_levels
assert_kernel_only exact_real_levels
assert_kernel_only exact_complex_levels
assert_kernel_only least_missing
assert_kernel_only exact_level_count
assert_kernel_only exact_real_level_count
end
end TetraStereo.Clar.Quantum.Ranks
