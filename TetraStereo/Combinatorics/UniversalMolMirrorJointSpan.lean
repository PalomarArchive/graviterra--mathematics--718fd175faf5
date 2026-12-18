module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Length control for joint observations of words

The span of the values on words of length less than n is a chain
starting at zero. One equality between successive terms makes the
span invariant under every letter and captures the empty word.
Consequently its limiting dimension bounds the necessary lengths,
even for an infinite alphabet.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
open Module

variable {A V : Type*} [AddCommGroup V] [Module ℚ V]

private def stage (r : List A → V) (n : ℕ) : Submodule ℚ V :=
  Submodule.span ℚ {x | ∃ v : List A, v.length < n ∧ r v = x}

private theorem stage_mono (r : List A → V) : Monotone (stage r) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨v,lv,rfl⟩
  exact ⟨v,lv.trans_le h,rfl⟩

private theorem stationary (r : List A → V) (T : A → V →ₗ[ℚ] V)
    (step : ∀ a w, r (a :: w) = T a (r w)) (n : ℕ)
    (stop : stage r (n+1) ≤ stage r n) (w : List A) : r w ∈ stage r n := by
  induction w with
  | nil => exact stop (Submodule.subset_span ⟨[],Nat.zero_lt_succ n,rfl⟩)
  | cons a w ih =>
    have shift : stage r n ≤ (stage r (n+1)).comap (T a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,lv,rfl⟩
      exact Submodule.subset_span ⟨a :: v,Nat.succ_lt_succ lv,step a v⟩
    rw [step]
    exact stop (shift ih)

variable [FiniteDimensional ℚ V]

/-- Use the actual dimension reached, which can be smaller than the
dimension of the ambient representation. -/
theorem reachable_span (r : List A → V) (T : A → V →ₗ[ℚ] V)
    (step : ∀ a w, r (a :: w) = T a (r w)) (w : List A) :
    r w ∈ Submodule.span ℚ {x | ∃ v : List A,
      v.length < finrank ℚ (Submodule.span ℚ (Set.range r)) ∧ r v = x} := by
  let S := Submodule.span ℚ (Set.range r)
  let d := finrank ℚ S
  change r w ∈ stage r d
  by_contra miss
  have grows (n : ℕ) (le : n ≤ d) : stage r n < stage r (n+1) := by
    refine lt_of_le_not_ge (stage_mono r (Nat.le_succ n)) (fun stop => ?_)
    exact miss (stage_mono r le (stationary r T step n stop w))
  have dim (n : ℕ) (hn : n ≤ d+1) : n ≤ finrank ℚ (stage r n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (grows n (by omega))))
  have incl : stage r (d+1) ≤ S := by
    apply Submodule.span_mono
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  exact Nat.not_succ_le_self d ((dim (d+1) le_rfl).trans (Submodule.finrank_mono incl))

theorem short_span_lt (r : List A → V) (T : A → V →ₗ[ℚ] V)
    (step : ∀ a w, r (a :: w) = T a (r w)) (w : List A) :
    r w ∈ Submodule.span ℚ {x | ∃ v : List A, v.length < finrank ℚ V ∧ r v = x} :=
  stage_mono r (Submodule.finrank_le (Submodule.span ℚ (Set.range r))) (reachable_span r T step w)

theorem short_span (r : List A → V) (T : A → V →ₗ[ℚ] V)
    (step : ∀ a w, r (a :: w) = T a (r w)) (w : List A) :
    r w ∈ Submodule.span ℚ {x | ∃ v : List A, v.length ≤ finrank ℚ V ∧ r v = x} := by
  have incl : stage r (finrank ℚ V) ≤
      Submodule.span ℚ {x | ∃ v : List A, v.length ≤ finrank ℚ V ∧ r v = x} := by
    apply Submodule.span_mono
    rintro _ ⟨v,lv,rfl⟩
    exact ⟨v,lv.le,rfl⟩
  exact incl (short_span_lt r T step w)

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
