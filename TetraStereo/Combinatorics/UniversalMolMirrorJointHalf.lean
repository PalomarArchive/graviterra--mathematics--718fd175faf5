module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointProfile
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Strict halving on an arbitrary subset of a permutation action

Each point moved by some group element is fixed by at most half of
the elements. The identity fixes all points, making the opposite
inequality strict for at least one element. The subset can be the
survivors of previous tests. Invariance is unnecessary.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint

variable {I G : Type} [Group G] [Fintype G] [DecidableEq I]

theorem fixed_sum (p : G →* Equiv.Perm I) (s : Finset I) :
    (∑ g : G, (s.filter fun i => p g i = i).card) =
      ∑ i ∈ s, (Finset.univ.filter fun g : G => p g i = i).card := by
  have e : (∑ g : G, ∑ i ∈ s, if p g i = i then (1 : ℕ) else 0) =
      ∑ i ∈ s, ∑ g : G, if p g i = i then (1 : ℕ) else 0 := Finset.sum_comm
  simpa only [Finset.sum_boole,Nat.cast_id] using e

theorem point_half (p : G →* Equiv.Perm I) (i : I) (moves : ∃ g : G, p g i ≠ i) :
    2 * (Finset.univ.filter fun g : G => p g i = i).card ≤ Fintype.card G := by
  obtain ⟨h,move⟩ := moves
  have inj : (Finset.univ.filter fun g : G => p g i = i).card ≤
      (Finset.univ.filter fun g : G => ¬ p g i = i).card := by
    apply Finset.card_le_card_of_injOn (fun g => h*g)
    · intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [map_mul,Equiv.Perm.mul_apply,(Finset.mem_filter.mp hg).2]
      exact move
    exact fun _ _ _ _ e => mul_left_cancel e
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : G => p g i = i)
  rw [Finset.card_univ] at e
  omega

theorem half (p : G →* Equiv.Perm I) (s : Finset I) (ne : s.Nonempty)
    (moves : ∀ i ∈ s, ∃ g : G, p g i ≠ i) :
    ∃ g : G, 2 * (s.filter fun i => p g i = i).card < s.card := by
  by_contra! bad
  have large : (∑ _g : G, s.card) < ∑ g : G, 2 * (s.filter fun i => p g i = i).card := by
    refine Finset.sum_lt_sum (fun g _ => bad g) ⟨1,Finset.mem_univ _,?_⟩
    have pos := Finset.card_pos.mpr ne
    simp only [map_one,Equiv.Perm.one_apply,Finset.filter_true]
    omega
  rw [← Finset.mul_sum,fixed_sum,Finset.mul_sum] at large
  have small : (∑ i ∈ s, 2 * (Finset.univ.filter fun g : G => p g i = i).card) ≤
      ∑ _i ∈ s, Fintype.card G :=
    Finset.sum_le_sum (fun i hi => point_half p i (moves i hi))
  have e := large.trans_le small
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm,lt_self_iff_false] at e

theorem clear_subset (p : G →* Equiv.Perm I) (s : Finset I) (k : ℕ)
    (small : s.card + 1 < 2^(k+1)) (moves : ∀ i ∈ s, ∃ g : G, p g i ≠ i) :
    ∃ ws : List G, ws.length ≤ k ∧ hits s (fixes p) ws = 0 := by
  induction k generalizing s with
  | zero =>
    refine ⟨[],le_rfl,?_⟩
    rw [hits_nil]
    change s.card + 1 < 2 at small
    omega
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],Nat.zero_le _,by simp⟩
    obtain ⟨g,hg⟩ := half p s ne moves
    have bound : (s.filter fun i => p g i = i).card + 1 < 2^(k+1) := by
      rw [pow_succ 2 (k+1)] at small
      omega
    obtain ⟨ws,len,z⟩ := ih _ bound (fun i hi => moves i (Finset.mem_filter.mp hi).1)
    refine ⟨g :: ws,Nat.succ_le_succ len,?_⟩
    rw [hits_cons]
    simpa only [fixes,decide_eq_true_eq] using z

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
