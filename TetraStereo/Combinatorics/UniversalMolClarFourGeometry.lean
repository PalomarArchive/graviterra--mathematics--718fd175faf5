module

public import TetraStereo.Combinatorics.UniversalMolClarFourFactor

@[expose] public section

/-! # The two perpendicular parity assignments on the honeycomb -/
namespace TetraStereo.Clar.Four
open Finset Function Hex Oblique
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {S : Finset (Pair E)} {v u a b : I}

def right (c : Chart E) (i : I) := decide ((c.R i).1 % 2 ≠ 0)
def left (c : Chart E) (j : I) := Stripe.tag c j

def edge (c : Chart E) (z : Bits I) (i j : I) :=
  embed (link (right c i) (left c j) (z (.inr i)) (z (.inl j)))

theorem edge_ne (c : Chart E) (z : Bits I) (i j) : edge c z i j ≠ 0 :=
  nz (links _ _ _ _)

theorem tests (c : Chart E) (vu : v ≠ u) (ab : a ≠ b)
    (q : left c b = !left c a) (p : right c u = !right c v) (z : Bits I) :
    ∃ y : Fin 4 → Bits I,
      (∀ l i j, i ≠ v → j ≠ b → edge c (y l) i j = edge c z i j) ∧
      Separates (fun l => value (edge c (y l)) v u a b) := by
  let y := fun k => Sum.elim (update (fun j => z (.inl j)) b (second k))
    (update (fun i => z (.inr i)) v (first k))
  refine ⟨y,fun l i j hi hj => ?_,?_⟩
  · simp only [edge,y,Sum.elim_inl,Sum.elim_inr,update_of_ne hj,update_of_ne hi]
  have h : (fun l => value (edge c (y l)) v u a b) =
      points (right c v) (left c a) (z (.inl a)) (z (.inr u)) := by
    funext l
    simp only [value,edge,y,Sum.elim_inl,Sum.elim_inr,update_of_ne ab,update_of_ne (Ne.symm vu),
      update_self,p,q,points,num,den,mul]
  rw [h]
  apply solve

theorem corner [Fintype I] (c : Chart E) (big : 1 < S.card) :
    ∃ v u a b, Corner (Varies combined S) v u a b ∧ Varies combined S v b ∧
      left c b = (!left c a) ∧ right c u = (!right c v) := by
  obtain ⟨v,u,a,b,k,g,l,r⟩ := corner_position c both big
  refine ⟨v,u,a,b,k,g,?_,?_⟩
  · unfold left
    cases pa : Stripe.tag c a <;> cases pb : Stripe.tag c b <;> simp_all
  rw [Bool.eq_iff_iff]
  simp [right,r,west,north]
  omega

assert_kernel_only tests
assert_kernel_only corner
end
end TetraStereo.Clar.Four
