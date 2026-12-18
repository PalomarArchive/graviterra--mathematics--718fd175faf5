module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointWords
public import TetraStereo.Combinatorics.UniversalMolMirrorJointSpan
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Short words span the paired return observations

A fixed-point observation alone does not describe how prepending a step
changes the result. Retain each start and finish in both actions. The
step then reindexes the start, a linear operation. Taking the diagonal
recovers the exact return vector with shared coefficients on both sides.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint

variable {A I : Type} [DecidableEq I]

def row (f g : A → Equiv.Perm I) (w : List (A × Bool)) : Bool × I → ℚ :=
  fun x => if run (if x.1 then g else f) w x.2 = x.2 then 1 else 0

private def transitions (f g : A → Equiv.Perm I) (w : List (A × Bool)) :
    Bool × I × I → ℚ :=
  fun x => if run (if x.1 then g else f) w x.2.1 = x.2.2 then 1 else 0

private def prepend (f g : A → Equiv.Perm I) (a : A × Bool) :
    (Bool × I × I → ℚ) →ₗ[ℚ] (Bool × I × I → ℚ) where
  toFun z x := z (x.1,step (if x.1 then g else f) a x.2.1,x.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diagonal : (Bool × I × I → ℚ) →ₗ[ℚ] (Bool × I → ℚ) where
  toFun z x := z (x.1,x.2,x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_short [Fintype I] (f g : A → Equiv.Perm I) (w : List (A × Bool)) :
    row f g w ∈ Submodule.span ℚ {x | ∃ v : List (A × Bool),
      v.length < 2 * (Fintype.card I)^2 ∧ row f g v = x} := by
  let n := 2 * (Fintype.card I)^2
  let S := Submodule.span ℚ {x | ∃ v : List (A × Bool), v.length < n ∧ row f g v = x}
  have h := short_span_lt (transitions f g) (prepend f g) (fun _ _ => rfl) w
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    ← pow_two] at h
  have lift : Submodule.span ℚ {z | ∃ v : List (A × Bool),
      v.length < n ∧ transitions f g v = z} ≤ S.comap diagonal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    change row f g v ∈ S
    exact Submodule.subset_span ⟨v,hv,rfl⟩
  exact lift h

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
