module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSchedule
public import TetraStereo.Combinatorics.UniversalMolClarTorusClar
public import TetraStereo.Combinatorics.UniversalMolClarTorusConnected
public import TetraStereo.Combinatorics.UniversalMolClarTorusSize

@[expose] public section

/-! # Sharp potential-setting exponents on a connected solid family of growing size -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

open Relation Torus

/-- The same 2-connected solid graph family exhibits the Clar-number
growth law and a pair of explicitly hard real orthogonal singlets. -/
theorem family (h : ℕ) (pos : 0 < h) :
    Hex.Solid (chart h) (cells h) ∧
    (∀ v w, EqvGen (Support.graph (edge h)) v w) ∧
    (∀ d v w, v ≠ d → w ≠ d →
      EqvGen (fun x y => x ≠ d ∧ y ≠ d ∧ Support.graph (edge h) x y) v w) ∧
    Fintype.card (Sites (Idx h)) = 50*h ∧
    Fintype.card (Hex.Edge (edge h)) = 66*h+2*(h-1) ∧
    (cells h).card = 17*h+(h-1) ∧
    ClarNumber (edge h) (7*h) ∧ Sharp (edge h) (7*h) ∧
    ∃ v w, Witness (edge h) (7*h) v w :=
  ⟨solid h,connected,after_deletion,sites h,edge_count h,cell_count h,Torus.clar h,Torus.sharp h pos,
    witness_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only family

end
end TetraStereo.Clar.Hidden
