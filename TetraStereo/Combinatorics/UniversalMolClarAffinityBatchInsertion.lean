module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchPrefix

@[expose] public section

/-! # Extracting centered Pauli insertions from partial probabilities -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def slots (u : Rays) (A T : Mask) (i : Site) :=
  if i ∈ T then S (u i) else if i ∈ A then mark (u i) else 1

def pure (u : Rays) (A T : Mask) := D (slots u A T)

theorem single_diff (w : Site → Mat) (i : Site) (a b : Mat) :
    D (Function.update w i (a-b)) =
      D (Function.update w i a) - D (Function.update w i b) := by
  simpa only [one_smul,neg_smul,one_mul,neg_mul,sub_eq_add_neg] using D_linear w i a b 1 (-1)

theorem pure_insert (u : Rays) (A T : Mask) {i : Site} (a : i ∉ A) (t : i ∉ T) :
    pure u A (insert i T) = pure u (insert i A) T - pure u A T := by
  let w := slots u A T
  have e : Function.update w i (mark (u i) - 1) = slots u A (insert i T) := by
    funext j
    by_cases h : j = i
    · subst j; simp [slots,mark]
    simp [slots,w,h]
  have d : Function.update w i (mark (u i)) = slots u (insert i A) T := by
    funext j
    by_cases h : j = i
    · subst j; simp [slots,t]
    simp [slots,w,h]
  have g : Function.update w i 1 = w := by
    have m : w i = 1 := by simp [w,slots,a,t]
    rw [←m,Function.update_eq_self]
  have h := single_diff w i (mark (u i)) 1
  rw [e,d,g] at h
  exact h

theorem extract (u : Rays) (A T : Mask) (d : Disjoint A T)
    (h : ∀ K, K ⊆ T → probe u (A ∪ K) = 0) : pure u A T = 0 := by
  induction T using Finset.induction_on generalizing A with
  | empty =>
    have e := h ∅ (by simp)
    unfold pure slots
    simpa only [Finset.notMem_empty,ite_false,union_empty,probe] using e
  | @insert i T t ih =>
    have x := disjoint_insert_right.mp d
    rw [pure_insert u A T x.1 t]
    have p := ih A x.2 (fun K s => h K (s.trans (subset_insert _ _)))
    have q := ih (insert i A) (disjoint_insert_left.mpr ⟨t,x.2⟩) fun K s => by
      rw [insert_union,←union_insert]
      exact h _ (insert_subset_insert i s)
    rw [p,q,sub_zero]

theorem Equal.first {u : Rays} {A T : Mask} (e : Equal A u) (h : T ⊆ A) :
    pure u ∅ T = 0 := by
  apply extract _ _ _ (by simp)
  intro K s
  rw [empty_union]
  exact e.zero K (.inl (s.trans h))

theorem Equal.next {u : Rays} {A T : Mask} (e : Equal A u) (h : Disjoint A T) :
    pure u A T = 0 :=
  extract _ _ _ h fun _ _ => e.zero _ (.inr subset_union_left)

assert_kernel_only Equal.first
assert_kernel_only Equal.next

end
end TetraStereo.Clar.Affinity.Batch
