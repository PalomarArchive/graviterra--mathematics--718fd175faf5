module

public import TetraStereo.Combinatorics.UniversalMolClarTrioLocal
public import TetraStereo.Combinatorics.UniversalMolClarFourFactor

@[expose] public section

/-! # The periodic three-axis assignment
Right sites in row y have color y modulo three. Left sites in that
row have the next color. At the variable corner, the two spectators
have the same color even though they lie on different sublattices.
-/
namespace TetraStereo.Clar.Trio
open Finset Function Hex Four
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {S : Finset (Pair E)} {v u a b : I}

def stripe (y : ℤ) : Axis := ⟨(y % 3).toNat,by omega⟩

theorem stripe_add (y : ℤ) : stripe (y+1) = next (stripe y) := by
  apply Fin.ext
  change ((y+1) % 3).toNat = ((y % 3).toNat + 1) % 3
  omega

def right (c : Chart E) (i : I) : Axis := stripe (c.R i).2
def left (c : Chart E) (j : I) : Axis := next (stripe (c.L j).2)

def edge (c : Chart E) (z : Bits I) (i j : I) :=
  embed (bond (right c i) (left c j) (z (.inr i)) (z (.inl j)))

theorem edge_ne (c : Chart E) (z : Bits I) (i j) : edge c z i j ≠ 0 :=
  nz (edges _ _ _ _)

theorem different (c : Chart E) (h : E v a) : right c v ≠ left c a := by
  have n : ∀ x, x ≠ next x ∧ x ≠ tip x := by decide +kernel
  have y : (c.L a).2 = (c.R v).2 ∨ (c.L a).2 = (c.R v).2+1 := by
    have t := c.near v a h
    unfold Neighbor at t
    omega
  unfold left right
  rcases y with h|h
  · rw [h];exact (n _).1
  rw [h,stripe_add]
  exact (n _).2

structure Local (c : Chart E) (S : Finset (Pair E)) (v u a b : I) : Prop where
  k : Oblique.Corner (Oblique.Varies combined S) v u a b
  first : left c a = next (right c v)
  next : right c u = Trio.next (right c v)
  last : left c b = tip (right c v)

theorem corner [Fintype I] (c : Chart E) (big : 1 < S.card) :
    ∃ v u a b, Local c S v u a b ∧ Oblique.Varies combined S v b := by
  obtain ⟨v,u,a,b,k,g,_,pr,pa,pb⟩ := Oblique.coordinates c both big
  refine ⟨v,u,a,b,⟨k,?_,?_,?_⟩,g⟩
  · rw [left,right,pa]
  · simp [right,pr,west,north,stripe_add]
  simp [left,right,pb,north,tip,stripe_add]

theorem tests {c : Chart E} (h : Local c S v u a b) (z : Bits I) :
    ∃ y : Fin 4 → Bits I,
      (∀ l i j, i ≠ v → j ≠ b → edge c (y l) i j = edge c z i j) ∧
      ∀ l, Oblique.value (edge c (y l)) v u a b =
        points (right c v) (z (.inl a)) (z (.inr u)) l := by
  let y := fun k => Sum.elim (update (fun j => z (.inl j)) b (second k))
    (update (fun i => z (.inr i)) v (first k))
  refine ⟨y,fun l i j hi hj => ?_,fun l => ?_⟩
  · simp only [edge,y,Sum.elim_inl,Sum.elim_inr,update_of_ne hj,update_of_ne hi]
  simp only [Oblique.value,edge,y,Sum.elim_inl,Sum.elim_inr,update_of_ne h.k.ab,
    update_of_ne (Ne.symm h.k.vu),update_self,h.first,h.next,h.last,points,num,den,mul]

assert_kernel_only different
assert_kernel_only corner
assert_kernel_only tests
end
end TetraStereo.Clar.Trio
