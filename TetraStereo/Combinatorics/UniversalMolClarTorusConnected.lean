module

public import TetraStereo.Combinatorics.UniversalMolClarTorusTour

@[expose] public section

/-! # The chains are two-vertex-connected

One missing vertex can destroy at most one of the two crossing edges
between a pair of tiles. Every nonempty chain therefore stays connected
after deleting any vertex.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Relation
open Support (graph)

variable {h : ℕ} {K : Sites (Idx h) → Prop}

theorem crossing (one : AtMostOneMissing K) {i j : Fin h} (eq : i.val+1 = j.val) :
    ∃ x y, retained K (place i x) (place j y) := by
  by_cases a : K (.inr (i,24)) ∧ K (.inl (j,0))
  · exact ⟨.inr 24,.inl 0,a.1,a.2,(bridge_edges eq).1⟩
  refine ⟨.inl 22,.inr 0,?_,?_,(bridge_edges eq).2⟩
  · by_contra n
    exact a ⟨by_contra (fun b => by have e := one _ _ n b;simp [place] at e),
      by_contra (fun b => by have e := one _ _ n b;simp [place] at e)⟩
  · by_contra n
    exact a ⟨by_contra (fun b => by have e := one _ _ n b;simp [place] at e),
      by_contra (fun b => by have e := one _ _ n b;simp [place] at e)⟩

theorem reach_all {K : Sites (Idx (h+1)) → Prop} (one : AtMostOneMissing K)
    {z : Sites Circle.Site} (a : K (place 0 z)) (i : Fin (h+1))
    (x : Sites Circle.Site) (b : K (place i x)) :
    EqvGen (retained K) (place 0 z) (place i x) := by
  induction i using Fin.induction generalizing x with
  | zero => exact tile_connected one 0 a b
  | succ i ih =>
    obtain ⟨v,w,t⟩ := crossing one (i := i.castSucc) (j := i.succ) rfl
    exact .trans _ _ _ (ih v t.1) (.trans _ _ _ (.rel _ _ t) (tile_connected one _ t.2.1 b))

theorem connected_kept (one : AtMostOneMissing K)
    (v w : Sites (Idx h)) (a : K v) (b : K w) : EqvGen (retained K) v w := by
  cases h with
  | zero => rcases v with ⟨i,_⟩|⟨i,_⟩ <;> exact Fin.elim0 i
  | succ h =>
    obtain ⟨z,hz⟩ : ∃ z, K (place 0 z) := by
      by_contra n
      push Not at n
      have e := place_injective _ (one _ _ (n (.inl 0)) (n (.inr 0)))
      cases e
    have path (u : Sites (Idx (h+1))) (hu : K u) : EqvGen (retained K) (place 0 z) u := by
      rcases u with ⟨i,x⟩|⟨i,x⟩
      · exact reach_all one hz i (.inl x) hu
      · exact reach_all one hz i (.inr x) hu
    exact .trans _ _ _ (.symm _ _ (path v a)) (path w b)

theorem connected (v w : Sites (Idx h)) : EqvGen (graph (edge h)) v w := by
  have one : AtMostOneMissing (fun _ : Sites (Idx h) => True) :=
    fun _ _ n _ => (n trivial).elim
  exact EqvGen.mono (r := retained (fun _ => True)) (p := graph (edge h))
    (fun _ _ e => e.2.2) v w (connected_kept one v w trivial trivial)

theorem after_deletion (d v w : Sites (Idx h)) (a : v ≠ d) (b : w ≠ d) :
    EqvGen (fun x y => x ≠ d ∧ y ≠ d ∧ graph (edge h) x y) v w := by
  have one : AtMostOneMissing (fun x => x ≠ d) := by
    intro x y nx ny
    exact (not_ne_iff.mp nx).trans (not_ne_iff.mp ny).symm
  exact connected_kept one v w a b

theorem biconnected (h : ℕ) (pos : 0 < h) :
    3 ≤ Fintype.card (Sites (Idx h)) ∧
    (∀ v w, EqvGen (graph (edge h)) v w) ∧
    ∀ d v w, v ≠ d → w ≠ d →
    EqvGen (fun x y => x ≠ d ∧ y ≠ d ∧ graph (edge h) x y) v w :=
  ⟨by rw [sites];omega,connected,after_deletion⟩

assert_kernel_only connected
assert_kernel_only biconnected
end
end TetraStereo.Clar.Torus
