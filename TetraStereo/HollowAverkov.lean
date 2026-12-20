module

public import TetraStereo.HollowClassification

@[expose] public section

/-!
# Averkov, Conjecture 8 (arXiv:1803.04852)

Dimension is k+1. The sequence f 1 k is the (k+1)-st Sylvester number
minus one. The first coordinate of exampleBody is the long intercept,
a harmless permutation of the axes. Volume is normalized by (k+1)!.
The affine equivalence in the last clause is onto on the whole lattice.
-/

open Set MeasureTheory
namespace Hollow
open Diameter Simplex

theorem averkov_conjecture_eight (k : ℕ) :
    MaximalPoly 1 (exampleBody 1 k) ∧
    ((k+1).factorial:ℝ)*volume.real (exampleBody 1 k) = (f 1 k:ℝ)^2 ∧
    ∀ P : Set (Space (k+1)), MaximalPoly 1 P →
      ((k+1).factorial:ℝ)*volume.real P ≤ (f 1 k:ℝ)^2 ∧
      (((k+1).factorial:ℝ)*volume.real P = (f 1 k:ℝ)^2 →
        ∃ A : Space (k+1) ≃ᵃ[ℝ] Space (k+1),
          A '' Diameter.Lattice (k+1) = Diameter.Lattice (k+1) ∧
          A '' exampleBody 1 k = P) := by
  obtain ⟨ex,vol⟩ := averkov_example k
  refine ⟨ex,vol,?_⟩
  intro P p
  refine ⟨averkov_bound (by omega) p,fun eq => ?_⟩
  cases k with
  | zero => exact Marked.interval_standard p (by simpa [f] using eq.ge)
  | succ k => exact Marked.classify (Nat.succ_pos _) p eq.ge

end Hollow
assert_kernel_only Hollow.averkov_conjecture_eight
#print axioms Hollow.averkov_conjecture_eight
#check Hollow.averkov_conjecture_eight
