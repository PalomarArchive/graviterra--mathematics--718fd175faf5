module

public import TetraStereo.Combinatorics.UniversalMolClarRanksWidth

@[expose] public section

/-! # Strict completeness from the two budgets

At the even cutoff, compare the real parts first. A further odd
Y weight contributes zero to both of them. The full diagonal block
then recovers the entire complex target, including the odd sector.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {T U : Table J} {r s i j m k : ℕ}

theorem recover_real_part (dt : RankBound (evenTable T) s) (du : RankBound U j)
    (agree : ∀ w, (yset w).card ≤ m → T w = U w) (even : Even m) (small : s < 2^(m+1)) :
    evenTable T = evenTable U := by
  refine strict dt (even_rank du) ?_ small
  intro w le
  by_cases h : Even (yset w).card
  · obtain ⟨a,ea⟩ := h
    obtain ⟨b,eb⟩ := even
    have e := agree w (by omega)
    rw [evenTable,evenTable,e]
  rw [evenTable,evenTable,ite_eq_right h,ite_eq_right h]

theorem real_rank_strict (dt : RankBound T i) (du : RankBound U j)
    (bound : RankBound (evenTable T) s) (agree : ∀ w, (yset w).card ≤ m → T w = U w)
    (even : Even m) (small : s < 2^(m+1)) : T = U :=
  shared_strict dt du bound (recover_real_part bound du agree even small) agree small

theorem y_upper (lim : Limits T r s) (du : RankBound U j)
    (agree : ∀ w, (yset w).card ≤ width (Fintype.card J) r s → T w = U w) : T = U := by
  obtain ⟨⟨a,ha,dt⟩,⟨b,hb,bound⟩⟩ := lim
  rcases width_cases (Fintype.card J) r s with e|small|⟨even,tiny⟩
  · exact funext fun w => agree w ((card_le_univ _).trans e)
  · exact strict dt du agree (ha.trans_lt small)
  exact real_rank_strict dt du bound agree even (hb.trans_lt tiny)

theorem cost_upper (lim : Limits T r s) (du : RankBound U j)
    (agree : ∀ w, cost w ≤ threshold (Fintype.card J) r s → T w = U w) : T = U := by
  refine y_upper lim du fun w le => agree w ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (card_le_univ _)) le

theorem cost_real_upper (lim : RealLimit T r) (du : RankBound U j)
    (agree : ∀ w, cost w ≤ realOrder (Fintype.card J) r → T w = U w) : T = U :=
  cost_upper lim.both du (by rw [threshold_real];exact agree)

theorem logical_upper {A : Ens (Spin (Fin k)) i} {B : Ens (Spin (Fin k)) j}
    (lim : Budget A r s)
    (agree : ∀ w, cost w ≤ threshold k r s → table A w = table B w) : gram A = gram B := by
  exact tomography.mp (cost_upper ((table_limits A).mpr lim) (ensemble_rank B)
    (by rw [Fintype.card_fin];exact agree))

theorem logical_real_upper {A : Ens (Spin (Fin k)) i} {B : Ens (Spin (Fin k)) j}
    (lim : RealBudget A r)
    (agree : ∀ w, cost w ≤ realOrder k r → table A w = table B w) : gram A = gram B :=
  logical_upper lim.both (by rw [threshold_real];exact agree)

assert_kernel_only recover_real_part
assert_kernel_only real_rank_strict
assert_kernel_only y_upper
assert_kernel_only cost_upper
assert_kernel_only cost_real_upper
assert_kernel_only logical_upper
assert_kernel_only logical_real_upper
end
end TetraStereo.Clar.Quantum.Ranks
