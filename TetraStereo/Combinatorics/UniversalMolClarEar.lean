module

public import TetraStereo.Combinatorics.UniversalMolClarSignals

@[expose] public section

/-! # Fusing a hexagon along one retained bond

The new path joins old right u to old left v, with successive
new sites a (left), b (right), c (left), d (right). Each new
drawing projects either unchanged or by replacing the three
edges ua, bc, dv by the old bond uv.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching
open scoped Classical
noncomputable section
abbrev More (I : Type*) := I ⊕ Bool

def extend {I : Type*} (E : I → I → Prop) (u v : I) : More I → More I → Prop
  | .inl i, .inl j => E i j
  | .inl i, .inr w => i = u ∧ w = false
  | .inr t, .inl j => t = true ∧ j = v
  | .inr t, .inr w => t = false ∨ w = true

variable {I : Type*} {E : I → I → Prop} {u v : I} {A : Perm (More I)}

def changed (A : Perm (More I)) (u : I) := decide (A (.inl u) = .inr false)
def collapse (A : Perm (More I)) (v : I) (i : I) := Sum.elim id (fun _ => v) (A (.inl i))

theorem local_rule (ha : Allowed (extend E u v) A) (i : I) :
    A (.inl i) = if changed A u = true ∧ i = u then .inr false else .inl (collapse A v i) := by
  split
  · next e => exact e.2.symm ▸ of_decide_eq_true e.1
  · next e =>
    unfold collapse
    cases h : A (.inl i) with
    | inl => rfl
    | inr b =>
      have g := ha (.inl i)
      rw [h] at g
      obtain ⟨rfl,rfl⟩ := g
      exact (e ⟨decide_eq_true h,rfl⟩).elim

theorem path (ha : Allowed (extend E u v) A) :
    A (.inr false) = .inr (changed A u) ∧
    A (.inr true) = if changed A u then .inl v else .inr true := by
  by_cases h : A (.inl u) = .inr false
  · simp only [changed,decide_eq_true h,ite_true]
    have f : A (.inr false) = .inr true := by
      have g := ha (.inr false)
      cases e : A (.inr false) with
      | inl b => simp [e,extend] at g
      | inr b =>
        cases b
        · cases A.injective (e.trans h.symm)
        rfl
    refine ⟨f,?_⟩
    have g := ha (.inr true)
    cases e : A (.inr true) with
    | inl b => simp [e,extend] at g; rw [g]
    | inr b =>
      simp [e,extend] at g
      subst b
      have := A.injective (e.trans f.symm)
      simp at this
  · simp only [changed,decide_eq_false h,Bool.false_eq_true,ite_false]
    have f : A (.inr false) = .inr false := by
      obtain ⟨i,e⟩ := A.surjective (.inr false)
      have g := ha i
      rw [e] at g
      cases i with
      | inl j =>
        obtain ⟨rfl,_⟩ := g
        exact (h e).elim
      | inr b =>
        cases b
        · exact e
        simp [extend] at g
    refine ⟨f,?_⟩
    obtain ⟨i,e⟩ := A.surjective (.inr true)
    have g := ha i
    rw [e] at g
    cases i with
    | inl j => simp [extend] at g
    | inr b =>
      cases b
      · simp [f] at e
      exact e

theorem old_edge (uv : E u v) (ha : Allowed (extend E u v) A) (i : I) :
    E i (collapse A v i) := by
  have g := ha (.inl i)
  unfold collapse
  cases h : A (.inl i) with
  | inl j => rw [h] at g; exact g
  | inr b => rw [h] at g;exact g.1.symm ▸ uv

theorem used (h : changed A u = true) : collapse A v u = v := by
  simp [collapse,of_decide_eq_true h]

theorem collapse_inj (ha : Allowed (extend E u v) A) : Function.Injective (collapse A v) := by
  intro i j e
  have p := local_rule ha i
  have q := local_rule ha j
  split at p <;> split at q
  · next h k => exact h.2.trans k.2.symm
  · next h _ =>
    have eq := (path ha).2
    rw [h.1,ite_eq_left rfl] at eq
    rw [← e,h.2,used h.1] at q
    cases A.injective (q.trans eq.symm)
  · next _ h =>
    have eq := (path ha).2
    rw [h.1,ite_eq_left rfl] at eq
    rw [e,h.2,used h.1] at p
    cases A.injective (p.trans eq.symm)
  · rw [e] at p
    exact Sum.inl.inj (A.injective (p.trans q.symm))

variable [Fintype I]

def old (uv : E u v) (ha : Allowed (extend E u v) A) : Drawing E :=
  ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (collapse_inj ha)),old_edge uv ha⟩

assert_kernel_only path
assert_kernel_only collapse_inj
end
end TetraStereo.Clar.Ear
