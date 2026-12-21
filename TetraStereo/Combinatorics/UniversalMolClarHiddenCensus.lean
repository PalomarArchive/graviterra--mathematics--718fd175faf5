module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenRise

@[expose] public section

/-! # A six-link Gaussian sign check for the three Pauli stripes -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop} {l : Layout I J n}

open Four

def triple (a b c : G) := gm (gm a b) c

def scalar (C : Site → Tri) (s : Bool) (z : Site → Bool) : G :=
  let t (i : Tri) := XYZ.bond (C (.inr i)) (C (.inl (step s i))) (z (.inr i)) (z (.inl (step s i)))
  triple (t 0) (t 1) (t 2)

private def three (a b c x y z : Tri) := agree a x + agree b y + agree c z

private theorem signs (a b c x y z : Tri)
    (r : a ≠ b ∧ a ≠ c ∧ b ≠ c) (l : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (e : three a b c x y z = three a b c y z x) (p : 0 < three a b c x y z) :
    three a b c x y z = 1 ∧ ∀ i j k u v w,
      0 ≤ (gm
        (gs (triple (XYZ.bond a x i u) (XYZ.bond b y j v) (XYZ.bond c z k w)))
        (triple (XYZ.bond a y i v) (XYZ.bond b z j w) (XYZ.bond c x k u))).1 := by
  revert b c x y z
  fin_cases a <;> decide +kernel

theorem census {C : Site → Tri} (d : Distinct C) (e : hits C false = hits C true)
    (p : 0 < hits C false) :
    hits C false = 1 ∧ ∀ z, 0 ≤ (gm (gs (scalar C false z)) (scalar C true z)).1 := by
  have r (i j) (q : i ≠ j) : C (.inr i) ≠ C (.inr j) := fun h => q (d.1 h)
  have l (i j) (q : i ≠ j) : C (.inl i) ≠ C (.inl j) := fun h => q (d.2 h)
  rw [hits,hits,Fin.sum_univ_three,Fin.sum_univ_three] at e
  rw [hits,Fin.sum_univ_three] at p
  have h := signs _ _ _ _ _ _
    ⟨r 0 1 (by decide),r 0 2 (by decide),r 1 2 (by decide)⟩
    ⟨l 0 1 (by decide),l 0 2 (by decide),l 1 2 (by decide)⟩ e p
  refine ⟨?_,fun z => h.2 (z (.inr 0)) (z (.inr 1)) (z (.inr 2))
    (z (.inl 0)) (z (.inl 1)) (z (.inl 2))⟩
  rw [hits,Fin.sum_univ_three]
  exact h.1

theorem Layout.one_color (v : l.Valid E) (c : Chart E) (k : Fin n) :
    hits ((l.groups (XYZ.shade c)).1 k) false = 1 :=
  (census (Layout.distinct v c k) (Layout.balance v (painted c) k) (Layout.positive v c k)).1

assert_kernel_only census
assert_kernel_only Layout.one_color

end
end TetraStereo.Clar.Hidden
