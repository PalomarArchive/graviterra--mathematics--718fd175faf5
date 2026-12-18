module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# A spanning list of actual admissible tests

Choose vectors in the image of the admissible tests and lift them back
to test indices. The selection uses only the vectors and admissibility,
so the same list works for every linear readout on their span.
No finiteness assumption on the test type is needed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
open Module Submodule

variable {V T : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem select_basis_exact (f : T → V) (P : T → Prop) :
    ∃ xs : List T, xs.length = finrank ℚ (span ℚ (f '' {t | P t})) ∧
      (∀ x ∈ xs, P x) ∧ ∀ t, P t → f t ∈ span ℚ (f '' {x | x ∈ xs}) := by
  obtain ⟨b,hb,sp,_⟩ := exists_fun_fin_finrank_span_eq ℚ (f '' {t | P t})
  let pick := fun i => (hb i).choose
  have spec (i) : P (pick i) ∧ f (pick i) = b i := (hb i).choose_spec
  refine ⟨List.ofFn pick,List.length_ofFn,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (spec i).1
  have sub : Set.range b ⊆ f '' {x | x ∈ List.ofFn pick} := by
    rintro _ ⟨i,rfl⟩
    exact ⟨pick i,List.mem_ofFn.mpr ⟨i,rfl⟩,(spec i).2⟩
  intro t ht
  apply span_mono sub
  rw [sp]
  exact subset_span ⟨t,ht,rfl⟩

theorem select_basis (f : T → V) (P : T → Prop) :
    ∃ xs : List T, xs.length ≤ finrank ℚ V ∧
      (∀ x ∈ xs, P x) ∧ ∀ t, P t → f t ∈ span ℚ (f '' {x | x ∈ xs}) := by
  obtain ⟨xs,len,rest⟩ := select_basis_exact f P
  exact ⟨xs,len.le.trans (Submodule.finrank_le _),rest⟩

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
