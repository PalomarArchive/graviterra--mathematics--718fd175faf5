module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenField

@[expose] public section

/-! # All three colors occur on both alternating triples of a sextet -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop} {l : Layout I J n}

theorem left_color (c : Chart E) {i j k : I} (a : E i j) (b : E i k)
    (e : XYZ.left c j = XYZ.left c k) : j = k := by
  have d := congrArg Fin.val e
  simp only [XYZ.left,XYZ.paint,Hex.south,Trio.stripe] at d
  have s := c.near i j a
  have t := c.near i k b
  unfold Neighbor at s t
  exact c.li (Prod.ext (by omega) (by omega))

theorem right_color (c : Chart E) {i j k : I} (a : E j i) (b : E k i)
    (e : XYZ.right c j = XYZ.right c k) : j = k := by
  have d := congrArg Fin.val e
  simp only [XYZ.right,XYZ.paint,Trio.stripe] at d
  have s := c.near j i a
  have t := c.near k i b
  unfold Neighbor at s t
  exact c.ri (Prod.ext (by omega) (by omega))

def Distinct (C : Site → Tri) : Prop :=
  Function.Injective (fun i => C (.inr i)) ∧ Function.Injective (fun i => C (.inl i))

theorem Layout.opposite (v : l.Valid E) (k : Fin n) (i : Tri) (s : Bool) :
    E (l.R (.inl (k,i))) (l.L (.inl (k,step s i))) := by
  have a := v (fun _ => s) (l.R (.inl (k,i)))
  rw [Layout.face] at a
  exact a

private theorem around3 {f : Tri → Tri} (h : ∀ i, f i ≠ f (turn i)) :
    Function.Injective f := by
  intro i j e
  have q : ∀ i j, i = j ∨ i = turn j ∨ j = turn i := by decide +kernel
  rcases q i j with g|rfl|rfl
  · exact g
  · exact (h _ e.symm).elim
  exact (h _ e).elim

theorem Layout.distinct (v : l.Valid E) (c : Chart E) (k : Fin n) :
    Distinct ((l.groups (XYZ.shade c)).1 k) := by
  have n : ∀ i, i ≠ turn i := by decide +kernel
  constructor
  · apply around3
    intro i h
    have e := right_color c (Layout.opposite v k i true)
      (Layout.opposite v k (turn i) false) h
    exact n i (congrArg Prod.snd (Sum.inl.inj (l.R.injective e)))
  apply around3
  intro i h
  have e := left_color c (Layout.opposite v k i false) (Layout.opposite v k i true) h
  exact n i (congrArg Prod.snd (Sum.inl.inj (l.L.injective e)))

assert_kernel_only Layout.distinct

end
end TetraStereo.Clar.Hidden
