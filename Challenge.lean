module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Averkov, Conjecture 8 (arXiv:1803.04852, pp. 2 and 10)

Write d = k + 1. We move the last coordinate in the paper to the front,
so the intercepts are s_d - 1, s_1, ..., s_{d-1}. The lattice and volume
are unchanged by this permutation. All definitions below are independent
of the proof's definitions.
-/

noncomputable section
open Set MeasureTheory
namespace AverkovLiteral

/-- Zero-based indexing. The empty product gives s₁ = 2. -/
def sylvester (n : ℕ) : ℕ :=
  1 + ∏ i : Fin n, sylvester i.val
termination_by n
decreasing_by exact i.isLt

/-- Coordinate intercepts in dimension k + 1, with the long axis first. -/
def intercept (k : ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons (sylvester k - 1) (fun i : Fin k => sylvester i.val)

/-- The convex hull of the origin and the d axis intercepts. -/
def simplex (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  convexHull ℝ (insert 0 (range fun i : Fin (k + 1) => Pi.single i (intercept k i : ℝ)))

/-- The full integer lattice in real coordinate space. -/
def grid (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, ∃ z : ℤ, x i = z}

/-- A full-dimensional convex hull of finitely many lattice points with no interior lattice point. -/
def hollowPoly {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  (∃ V : Set (Fin d → ℝ), V.Finite ∧ V ⊆ grid d ∧ convexHull ℝ V = P) ∧
  (interior P).Nonempty ∧ Disjoint (grid d) (interior P)

/-- No strictly larger hollow lattice polytope contains this one. -/
def maximalPoly {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  hollowPoly P ∧ ∀ Q, hollowPoly Q → P ⊆ Q → Q = P

/-- Ordinary volume, attained maximum, and uniqueness modulo lattice automorphisms. -/
theorem conjecture_eight (k : ℕ) :
    maximalPoly (simplex k) ∧
    volume.real (simplex k) = ((sylvester k : ℝ) - 1) ^ 2 / (k + 1).factorial ∧
    ∀ P : Set (Fin (k + 1) → ℝ), maximalPoly P →
      volume.real P ≤ volume.real (simplex k) ∧
      (volume.real P = volume.real (simplex k) →
        ∃ A : (Fin (k + 1) → ℝ) ≃ᵃ[ℝ] (Fin (k + 1) → ℝ),
          A '' grid (k + 1) = grid (k + 1) ∧ A '' simplex k = P) := by
  sorry

end AverkovLiteral
