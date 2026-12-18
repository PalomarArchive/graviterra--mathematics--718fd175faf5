module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointFirst
public import TetraStereo.Combinatorics.UniversalMolMirrorJointHalf

@[expose] public section

/-!
# A logarithmic set of tests has exactly the group's fixed points

Keep just those sites moved by the group. If some site has been removed,
strict halving suffices. If all sites remain, the first step benefits
from the integrality of the average number of fixed points.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
open Finset
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

theorem clear (p : G →* Equiv.Perm I) (s : Finset I) (k : ℕ)
    (small : Fintype.card I < 2^(k+1)) (move : ∀ i ∈ s, ∃ g, p g i ≠ i) :
    ∃ ws : List G, ws.length ≤ k ∧ hits s (fixes p) ws = 0 := by
  by_cases slack : s.card + 1 < 2^(k+1)
  · exact clear_subset p s k slack move
  have card := card_le_univ s
  have eq : s = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  subst s
  by_cases empty : IsEmpty I
  · exact ⟨[],Nat.zero_le _,by simp⟩
  let _ := not_isEmpty_iff.mp empty
  obtain ⟨g,few⟩ := first p (fun i => move i (mem_univ _))
  cases k with
  | zero => change Fintype.card I < 2 at small; omega
  | succ k =>
    rw [pow_succ _ (k+1)] at small
    obtain ⟨ws,n,z⟩ := clear_subset p (univ.filter (fun i => p g i = i)) k
      (by omega) (fun i _ => move i (mem_univ _))
    refine ⟨g::ws,Nat.succ_le_succ n,?_⟩
    rw [hits_cons]
    simpa only [fixes,decide_eq_true_eq] using z

theorem select (p : G →* Equiv.Perm I) (k : ℕ) (small : Fintype.card I < 2^(k+1)) :
    ∃ ws : List G, ws.length ≤ k ∧ ∀ i, (∀ w ∈ ws, p w i = i) → ∀ g, p g i = i := by
  classical
  let s := univ.filter (fun i => ∃ g, p g i ≠ i)
  obtain ⟨ws,n,z⟩ := clear p s k small (fun _ h => (mem_filter.mp h).2)
  refine ⟨ws,n,fun i h g => ?_⟩
  by_contra ne
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,g,ne⟩
  have hit : 0 < hits s (fixes p) ws := by
    apply card_pos.mpr
    exact ⟨i,mem_filter.mpr ⟨hi, List.all_eq_true.mpr
      (fun w hw => decide_eq_true (h w hw))⟩⟩
  exact (Nat.lt_irrefl _) (z ▸ hit : 0 < 0)

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
