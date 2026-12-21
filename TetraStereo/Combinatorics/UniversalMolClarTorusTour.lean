module

public import TetraStereo.Combinatorics.UniversalMolClarTorusRim
public import TetraStereo.Combinatorics.UniversalMolClarSupportHoneycomb

@[expose] public section

/-! # A Hamiltonian cycle keeps each tile connected after one deletion

The two drawings P and Q of the circle example already supply the
cycle. Starting just after the missing position visits all remaining
vertices before returning to it.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Relation
open Support (graph)

def tourAt (k : Fin 50) : Sites Circle.Site :=
  let i := Circle.walkQ ⟨k.val/2,by omega⟩
  if k.val % 2 = 0 then .inr i else .inl (Circle.Q i)

def tourPos : Sites Circle.Site → Fin 50
  | .inr r => ⟨2*(Circle.posQ r).val,by omega⟩
  | .inl l => ⟨2*(Circle.posQ (Circle.invQ l)).val + 1,by omega⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def tour : Fin 50 ≃ Sites Circle.Site where
  toFun := tourAt
  invFun := tourPos
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

private instance : DecidableRel (graph Patch50.G.edge) := by
  rintro (x|x) (y|y) <;> simp only [graph,Patch.edge] <;> infer_instance

theorem hamiltonian : ∀ k, graph Patch50.G.edge (tour k) (tour (k+1)) := by
  decide +kernel

variable {h : ℕ}

def AtMostOneMissing {V : Type*} (K : V → Prop) := ∀ x y, ¬ K x → ¬ K y → x = y

def retained (K : Sites (Idx h) → Prop) (x y : Sites (Idx h)) :=
  K x ∧ K y ∧ graph (edge h) x y

theorem place_injective (i : Fin h) : Function.Injective (place i) :=
  Sum.map_injective.mpr ⟨fun _ _ e => (Prod.mk.inj e).2,fun _ _ e => (Prod.mk.inj e).2⟩

theorem placed (i : Fin h) {a b : Sites Circle.Site} (e : graph Patch50.G.edge a b) :
    graph (edge h) (place i a) (place i b) := by
  cases a <;> cases b <;> simp only [graph] at e
  all_goals exact Or.inl ⟨rfl,e⟩

variable {K : Sites (Idx h) → Prop}

theorem tour_start (one : AtMostOneMissing K) (i : Fin h) :
    ∃ d : Fin 50, ∀ x, x ≠ d → K (place i (tour x)) := by
  by_cases m : ∃ x, ¬K (place i (tour x))
  · obtain ⟨d,hd⟩ := m
    exact ⟨d,fun x neq => by_contra fun n =>
      neq (tour.injective (place_injective i (one _ _ n hd)))⟩
  · exact ⟨0,fun x _ => by_contra fun n => m ⟨x,n⟩⟩

theorem rotate_tour (i : Fin h) (d : Fin 50)
    (keep : ∀ x, x ≠ d → K (place i (tour x))) (v : Sites Circle.Site)
    (hv : K (place i v)) :
    EqvGen (retained K) (place i (tour (d+1))) (place i v) := by
  have step (x : Fin 50) (a : K (place i (tour x))) (b : K (place i (tour (x+1)))) :
      EqvGen (retained K) (place i (tour x)) (place i (tour (x+1))) :=
    .rel _ _ ⟨a,b,placed i (hamiltonian x)⟩
  have safe (j : Fin 49) : K (place i (tour (d+j.succ))) := by
    apply keep
    intro e
    exact j.succ_ne_zero (add_left_cancel (e.trans (add_zero d).symm))
  have reach (j : Fin 49) :
      EqvGen (retained K) (place i (tour (d+1))) (place i (tour (d+j.succ))) := by
    induction j using Fin.induction with
    | zero => exact .refl _
    | succ j ih =>
      have add : j.succ.succ = j.castSucc.succ + 1 :=
        (show ∀ k : Fin 48, k.succ.succ = k.castSucc.succ + 1 by decide +kernel) j
      have b := safe j.succ
      rw [add,← add_assoc] at b ⊢
      exact .trans _ _ _ ih (step _ (safe _) b)
  obtain ⟨j,rfl⟩ := tour.surjective v
  obtain ⟨k,rfl⟩ : ∃ k : Fin 50, d+k = j := ⟨j-d,add_sub_cancel d j⟩
  cases k using Fin.cases with
  | zero =>
    rw [add_zero] at hv ⊢
    exact .symm _ _ (step _ hv (safe 0))
  | succ k => exact reach k

theorem tile_connected (one : AtMostOneMissing K) (i : Fin h) {x y : Sites Circle.Site}
    (a : K (place i x)) (b : K (place i y)) :
    EqvGen (retained K) (place i x) (place i y) := by
  obtain ⟨d,t⟩ := tour_start one i
  exact .trans _ _ _ (.symm _ _ (rotate_tour i d t x a)) (rotate_tour i d t y b)

assert_kernel_only hamiltonian
assert_kernel_only tile_connected
end
end TetraStereo.Clar.Torus
