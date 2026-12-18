module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortBasic
public import TetraStereo.Combinatorics.UniversalMolMirrorJointSpan
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Paired return observations for partial moves

Retain each possible start and finish in both systems. Prepending a
letter selects the row at the next site, or the zero row when the move
is absent. This is still linear, so no extra state is needed for failure.
Taking the diagonal then retains the two systems' return indicators
with a common choice of coefficients.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} [DecidableEq I]

def row (p q : System A I) (w : List (A × Bool)) : Bool × I → ℚ :=
  fun x => if run (if x.1 then q else p) w x.2 = some x.2 then 1 else 0

private def transitions (p q : System A I) (w : List (A × Bool)) :
    Bool × I × I → ℚ :=
  fun x => if run (if x.1 then q else p) w x.2.1 = some x.2.2 then 1 else 0

private def entry (d : Bool) (j : I) : Option I → (Bool × I × I → ℚ) →ₗ[ℚ] ℚ
  | none => 0
  | some i => LinearMap.proj (d,i,j)

private def prepend (p q : System A I) (a : A × Bool) :
    (Bool × I × I → ℚ) →ₗ[ℚ] (Bool × I × I → ℚ) :=
  LinearMap.pi fun x => entry x.1 x.2.2 ((if x.1 then q else p).step a x.2.1)

private theorem transitions_cons (p q : System A I) (a : A × Bool) (w : List (A × Bool)) :
    transitions p q (a :: w) = prepend p q a (transitions p q w) := by
  funext x
  cases e : (if x.1 then q else p).step a x.2.1 <;> simp [transitions,run,prepend,e,entry]

private def diagonal : (Bool × I × I → ℚ) →ₗ[ℚ] (Bool × I → ℚ) where
  toFun z x := z (x.1,x.2,x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_short [Fintype I] (p q : System A I) (w : List (A × Bool)) :
    row p q w ∈ Submodule.span ℚ {x | ∃ v : List (A × Bool),
      v.length < 2 * (Fintype.card I)^2 ∧ row p q v = x} := by
  let n := 2 * (Fintype.card I)^2
  let S := Submodule.span ℚ {x | ∃ v : List (A × Bool), v.length < n ∧ row p q v = x}
  have h := Joint.short_span_lt (transitions p q) (prepend p q) (transitions_cons p q) w
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    ← pow_two] at h
  have lift : Submodule.span ℚ {z | ∃ v : List (A × Bool),
      v.length < n ∧ transitions p q v = z} ≤ S.comap diagonal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    change row p q v ∈ S
    exact Submodule.subset_span ⟨v,hv,rfl⟩
  exact lift h

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
