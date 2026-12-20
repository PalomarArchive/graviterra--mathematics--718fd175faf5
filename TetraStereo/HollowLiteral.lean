module

public import TetraStereo.HollowAverkov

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

def intercept (k : ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons (sylvester k - 1) (fun i : Fin k => sylvester i.val)

/-- The convex hull of the origin and the d axis intercepts. -/
def simplex (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  convexHull ℝ (insert 0 (range fun i : Fin (k + 1) => Pi.single i (intercept k i : ℝ)))

def grid (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, ∃ z : ℤ, x i = z}

def hollowPoly {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  (∃ V : Set (Fin d → ℝ), V.Finite ∧ V ⊆ grid d ∧ convexHull ℝ V = P) ∧
  (interior P).Nonempty ∧ Disjoint (grid d) (interior P)

def maximalPoly {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  hollowPoly P ∧ ∀ Q, hollowPoly Q → P ⊆ Q → Q = P

section Bridges
open Hollow Hollow.Simplex

theorem sylvester_eq (n : ℕ) : sylvester n = f 1 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [sylvester, Nat.add_comm 1, Shear.prod_identity, one_mul, Shear.H,
      ← Fin.prod_univ_eq_prod_range]
    apply congrArg (fun a : ℕ => a + 1)
    exact Finset.prod_congr rfl (fun i _ => ih i.val i.isLt)

theorem intercept_eq (k : ℕ) (i : Fin (k + 1)) : (intercept k i : ℝ) = axes 1 k i := by
  cases i using Fin.cases <;> simp [intercept, axes, sylvester_eq, Shear.L]

theorem simplex_eq (k : ℕ) : simplex k = exampleBody 1 k := by
  rw [simplex, exampleBody, ← hull _ (axes_pos zero_lt_one k)]
  apply congrArg (convexHull ℝ)
  have axis (i : Fin (k + 1)) :
      Pi.single i (intercept k i : ℝ) = vertex (axes 1 k) (some i) := by
    ext j
    simp [Pi.single_apply, vertex, intercept_eq, eq_comm]
  ext x
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, (axis i).symm⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, axis i⟩

theorem grid_eq (d : ℕ) : grid d = lattice d := by
  ext x
  constructor
  · intro hx
    choose z hz using (show ∀ i, ∃ z : ℤ, x i = z from hx)
    exact ⟨z, (funext hz).symm⟩
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩

variable {d : ℕ} {P : Set (Fin d → ℝ)}

theorem hollow_iff :
    hollowPoly P ↔ LatticePolytope P ∧ (interior P).Nonempty ∧ Avoids 1 P := by
  simp only [hollowPoly, LatticePolytope, Avoids, grid_eq, disjoint_left, Nat.cast_one, one_smul]

theorem maximal_iff : maximalPoly P ↔ MaximalPoly 1 P := by
  constructor
  · rintro ⟨h, m⟩
    obtain ⟨p, full, avoid⟩ := hollow_iff.mp h
    exact ⟨p, full, avoid, fun Q q a sub =>
      m Q (hollow_iff.mpr ⟨q, full.mono (interior_mono sub), a⟩) sub⟩
  · rintro ⟨p, full, avoid, m⟩
    refine ⟨hollow_iff.mpr ⟨p, full, avoid⟩, fun Q h => ?_⟩
    obtain ⟨q, _, a⟩ := hollow_iff.mp h
    exact m Q q a

end Bridges

/-- Ordinary volume, attained maximum, and uniqueness modulo lattice automorphisms. -/
theorem conjecture_eight (k : ℕ) :
    maximalPoly (simplex k) ∧
    volume.real (simplex k) = ((sylvester k : ℝ) - 1) ^ 2 / (k + 1).factorial ∧
    ∀ P : Set (Fin (k + 1) → ℝ), maximalPoly P →
      volume.real P ≤ volume.real (simplex k) ∧
      (volume.real P = volume.real (simplex k) →
        ∃ A : (Fin (k + 1) → ℝ) ≃ᵃ[ℝ] (Fin (k + 1) → ℝ),
          A '' grid (k + 1) = grid (k + 1) ∧ A '' simplex k = P) := by
  obtain ⟨hm, hv, hb⟩ := Hollow.averkov_conjecture_eight k
  have pos : 0 < ((k + 1).factorial : ℝ) := by positivity
  rw [simplex_eq]
  refine ⟨maximal_iff.mpr hm, ?_, ?_⟩
  · rw [sylvester_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans hv)
  · intro P hP
    obtain ⟨le, eq⟩ := hb P (maximal_iff.mp hP)
    refine ⟨(mul_le_mul_iff_right₀ pos).mp (le.trans_eq hv.symm), ?_⟩
    intro he
    rw [grid_eq]
    exact eq (by rw [he, hv])

end AverkovLiteral

assert_kernel_only AverkovLiteral.sylvester_eq
assert_kernel_only AverkovLiteral.intercept_eq
assert_kernel_only AverkovLiteral.simplex_eq
assert_kernel_only AverkovLiteral.grid_eq
assert_kernel_only AverkovLiteral.hollow_iff
assert_kernel_only AverkovLiteral.maximal_iff
assert_kernel_only AverkovLiteral.conjecture_eight
#print axioms AverkovLiteral.conjecture_eight
#check AverkovLiteral.conjecture_eight
