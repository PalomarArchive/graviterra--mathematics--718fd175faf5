module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointProfile
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A strict first reduction for a finite action with no singleton orbit

Burnside's count makes the mean an integer. Two distinct points in
every orbit bound it by the integer part of half the population.
The identity fixes everyone, so some element lies strictly below this
bound. For seven points this leaves at most two, not three.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
open MulAction

variable {I G : Type} [Group G] [Fintype I]

private theorem half [MulAction G I] [Fintype (orbitRel.Quotient G I)]
    (moved : ∀ i : I, ∃ g : G, g • i ≠ i) :
    Fintype.card (orbitRel.Quotient G I) ≤ Fintype.card I / 2 := by
  let Ω := orbitRel.Quotient G I
  let f : Ω × Bool → I := fun z =>
    if z.2 then (moved z.1.out).choose • z.1.out else z.1.out
  have proj (a : Ω) (b : Bool) : Quotient.mk (orbitRel G I) (f (a,b)) = a := by
    cases b
    · exact Quotient.out_eq a
    exact (Quotient.sound (s := orbitRel G I)
      (show (moved a.out).choose • a.out ∈ orbit G a.out from ⟨_,rfl⟩)).trans
      (Quotient.out_eq a)
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have same := (proj a b).symm.trans
      ((congrArg (Quotient.mk (orbitRel G I)) e).trans (proj c d))
    subst c
    cases b <;> cases d
    · rfl
    · exact ((moved a.out).choose_spec e.symm).elim
    · exact ((moved a.out).choose_spec e).elim
    rfl
  have small := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_bool] at small
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr small

variable [Fintype G] [Nonempty I] [DecidableEq I]

theorem first (p : G →* Equiv.Perm I) (moved : ∀ i, ∃ g, p g i ≠ i) :
    ∃ g, (Finset.univ.filter (fun i => p g i = i)).card < Fintype.card I / 2 := by
  classical
  let _ : MulAction G I := {
    smul := fun g i => p g i
    one_smul := fun i => by change p 1 i = i; simp
    mul_smul := fun g h i => by change p (g*h) i = p g (p h i); rw [map_mul]; rfl }
  let _ : Fintype (orbitRel.Quotient G I) := Fintype.ofFinite _
  let F := fun g => (Finset.univ.filter (fun i => p g i = i)).card
  have burn : (∑ g, F g) = Fintype.card (orbitRel.Quotient G I) * Fintype.card G := by
    rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group]
    apply Finset.sum_congr rfl
    intro g _
    change F g = Fintype.card {i : I // p g i = i}
    rw [Fintype.card_subtype]
  by_contra h
  have lower (g : G) : Fintype.card I / 2 ≤ F g := le_of_not_gt (fun lt => h ⟨g,lt⟩)
  have strict : Fintype.card I / 2 < F 1 := by
    have pos : 0 < Fintype.card I := Fintype.card_pos
    simp [F]
    omega
  have over : (∑ _g : G, Fintype.card I / 2) < ∑ g, F g :=
    Finset.sum_lt_sum (fun g _ => lower g) ⟨1, Finset.mem_univ _, strict⟩
  rw [burn,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] at over
  exact over.not_ge (Nat.mul_le_mul_right _ (half (G:=G) (I:=I) moved))

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
