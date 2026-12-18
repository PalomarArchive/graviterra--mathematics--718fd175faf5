module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointSelection
public import TetraStereo.Combinatorics.UniversalMolMirrorJointOrbit
public import TetraStereo.Combinatorics.UniversalMolMirrorJointImage

@[expose] public section

/-!
# Joint returns determine a finite action at logarithmic order

Use the subgroup fixing every common returner in the first action.
On the second action, at most k elements of this subgroup already cut
out all its fixed points. This gives an inequality on the original
counts. Reversing the two actions gives equality. The group of tests
may be infinite, and neither action needs to be transitive.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
open Finset
variable {G I : Type} [Fintype I] [DecidableEq I] [Group G]

private def lock (p : G →* Equiv.Perm I) (xs : List G) : Subgroup G where
  carrier := {g | ∀ i, (∀ w ∈ xs, p w i = i) → p g i = i}
  one_mem' i _ := by rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb i h
    rw [map_mul,Equiv.Perm.mul_apply,hb i h,ha i h]
  inv_mem' := by
    intro a ha i h
    rw [map_inv]
    exact (p a).symm_apply_eq.mpr (ha i h).symm

private theorem le_of_test (p : G →* Equiv.Perm I) (xs ys : List G)
    (sub : ∀ i, (∀ g ∈ xs, p g i = i) → ∀ g ∈ ys, p g i = i) :
    hits univ (fixes p) xs ≤ hits univ (fixes p) ys := by
  apply card_le_card
  intro i h
  simp only [mem_filter,mem_univ,true_and,List.all_eq_true,fixes,decide_eq_true_eq] at h ⊢
  exact sub i h

theorem compare [Fintype G] (p q : G →* Equiv.Perm I) (k : ℕ)
    (small : Fintype.card I < 2^(k+1))
    (h : ∀ ws : List G, ws.length ≤ k → hits univ (fixes p) ws ≤ hits univ (fixes q) ws)
    (xs : List G) : hits univ (fixes p) xs ≤ hits univ (fixes q) xs := by
  classical
  let H := lock p xs
  obtain ⟨zs,n,cut⟩ := select (q.comp H.subtype) k small
  let ys := zs.map (fun z : H => z.val)
  refine le_trans (le_of_test p xs ys ?_)
    (le_trans (h ys (by simpa [ys] using n)) (le_of_test q ys xs ?_))
  · intro i a w hw
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    exact z.property i a
  intro i a w hw
  let z : H := ⟨w,fun j fixed => fixed w hw⟩
  exact cut i (fun t ht => a t.val (List.mem_map_of_mem ht)) z

theorem finite_complete [Fintype G] (p q : G →* Equiv.Perm I) (k : ℕ)
    (small : Fintype.card I < 2^(k+1))
    (h : ∀ ws : List G, ws.length ≤ k → hits univ (fixes p) ws = hits univ (fixes q) ws) :
    ∃ u : Equiv.Perm I, ∀ g i, u (p g i) = q g (u i) :=
  conjugate p q (profiles p q fun xs => le_antisymm
    (compare p q k small (fun ws n => (h ws n).le) xs)
    (compare q p k small (fun ws n => (h ws n).ge) xs))

theorem complete (p q : G →* Equiv.Perm I) (k : ℕ)
    (small : Fintype.card I < 2^(k+1))
    (h : ∀ ws : List G, ws.length ≤ k → hits univ (fixes p) ws = hits univ (fixes q) ws) :
    ∃ u : Equiv.Perm I, ∀ g i, u (p g i) = q g (u i) :=
  transfer k (fun r s => finite_complete r s k small) p q h

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
