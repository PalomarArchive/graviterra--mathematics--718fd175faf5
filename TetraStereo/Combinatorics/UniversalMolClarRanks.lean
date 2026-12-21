module

public import TetraStereo.Combinatorics.UniversalMolClarRanksPrices

@[expose] public section

/-! # Sharp orders for rank and rank of the real part

Both rank bounds may be arbitrary positive integers. Real density
matrices have their own sharp order against arbitrary complex rivals.
The targets live on a fixed cover of six-spin rings with any fixed
singlets. The order counts physical spins retained in a marginal.

See also exact_cost and exact_y for the logical thresholds, and
exact_levels for the exact supports criterion in arbitrary local
dimensions.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {k r s t : ℕ}

theorem width_clip (k r s : ℕ) : width k r s = width k (min r s) s := by
  rcases le_total r s with le|le
  · rw [min_eq_left le]
  rw [min_eq_right le]
  have e : Nat.log 2 s ≤ Nat.log 2 r := Nat.log_mono_right le
  unfold width roundEven ordinary
  omega

theorem threshold_clip (k r s : ℕ) : threshold k r s = threshold k (min r s) s := by
  rw [threshold,threshold,width_clip k r s]

theorem two_budget_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (t : ℕ) :
    Determines D k t (fun A => OnCover A ∧ Budget A r s) ↔
      2*k + min k (min (1 + Nat.log 2 r) (2 * ((1 + Nat.log 2 s) / 2))) ≤ t := by
  change _ ↔ threshold k r s ≤ t
  constructor
  · intro h
    rw [threshold_clip]
    apply (exact_order D hk (le_min hr hs) (min_le_right r s) t).mp
    rintro _ _ A B a b ⟨m,d,e⟩ g
    exact h A B a b ⟨m,rank_mono d (min_le_left _ _),e⟩ g
  rintro le _ _ A B _ _ ⟨h,lim⟩ e
  exact physical_upper hk h lim (e.mono le)

theorem real_density_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Determines D k t (fun A => OnCover A ∧ RealBudget A r) ↔
      2*k + min k (2 * ((1 + Nat.log 2 r) / 2)) ≤ t :=
  exact_real_order D hk hr t

theorem two_budget_cost (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (t : ℕ) :
    Logical (fun w : Word (Fin k) => cost w ≤ t) (fun A => Budget A r s) ↔
      2*k + min k (min (1 + Nat.log 2 r) (2 * ((1 + Nat.log 2 s) / 2))) ≤ t := by
  change _ ↔ threshold k r s ≤ t
  constructor
  · intro h
    rw [threshold_clip]
    apply (exact_cost hk (le_min hr hs) (min_le_right r s) t).mp
    rintro _ _ A B a b ⟨d,e⟩ g
    exact h A B a b ⟨rank_mono d (min_le_left _ _),e⟩ g
  intro le i j A B _ _ lim e
  exact logical_upper lim (fun _ hw => e _ (hw.trans le))

theorem two_budget_levels (G : Fin k → Type*) [∀ j, Fintype (G j)] [∀ j, Nontrivial (G j)]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (F : Finset (Fin k) → Prop) :
    LevelTests G F (fun A => Budget A r s) ↔
      ∀ S, S.card ≤ min k (min (1 + Nat.log 2 r) (2 * ((1 + Nat.log 2 s) / 2))) → F S := by
  change _ ↔ ∀ S, S.card ≤ width k r s → F S
  constructor
  · intro h
    rw [width_clip]
    apply (exact_levels G hk (le_min hr hs) (min_le_right r s) F).mp
    rintro _ _ A B a b ⟨d,e⟩ g
    exact h A B a b ⟨rank_mono d (min_le_left _ _),e⟩ g
  intro cover i j A B _ _ lim g
  exact levels_upper lim (by rw [Fintype.card_fin];exact cover) g

theorem exact_prices (G : Fin k → Type*) [∀ j, Fintype (G j)] [∀ j, Nontrivial (G j)]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (t : ℕ) :
    PriceTests G t (fun A => Budget A r s) ↔ threshold k r s ≤ t := by
  constructor
  · intro h
    exact (two_budget_cost hk hr hs t).mp
      (price_restrict h (fun _ f lim => Budget.encoded lim (product_real (include_real f))))
  intro le i j A B _ _ lim data
  exact levels_upper lim (fun _ l => l) (data.agrees (by rw [Fintype.card_fin];exact le))

theorem exact_real_prices (G : Fin k → Type*) [∀ j, Fintype (G j)] [∀ j, Nontrivial (G j)]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    PriceTests G t (fun A => RealBudget A r) ↔ realOrder k r ≤ t := by
  constructor
  · intro h
    exact (exact_real_cost hk hr t).mp
      (price_restrict h (fun _ f lim => RealBudget.encoded lim (product_real (include_real f))))
  intro le i j A B a b lim data
  exact (exact_prices G hk hr hr t).mpr (by rw [threshold_real];exact le)
    A B a b lim.both data

assert_kernel_only two_budget_order
assert_kernel_only real_density_order
assert_kernel_only two_budget_cost
assert_kernel_only two_budget_levels
assert_kernel_only exact_prices
assert_kernel_only exact_real_prices
end
end TetraStereo.Clar.Quantum.Ranks
