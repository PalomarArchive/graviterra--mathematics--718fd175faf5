module

public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-!
# The exact integer delay under pairwise exclusions

A word records probe multiplicities. Pair tests include repeated probes.
The minimum ranges over both the finite alphabet and all legal real tables.
The final theorem expresses the result on the probability simplex.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v
section
variable {I : Type*} [Fintype I]

/-- Undirected natural weights with zero diagonal. -/
structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

end
section
variable {I J : Type*} [Fintype I] [Fintype J]
/-- Unit upper bound, at most one positive row per column, and the pair tests. -/
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

end
section
variable {I : Type u} [Fintype I]
/-- Total product weight of increasing paths ending at i, including the singleton. -/
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i

/-- An injective ranking minimizing total path weight. -/
def Cheapest (G : Graph I) (f : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ t : I → ℕ, Function.Injective t →
    ∑ i, paths G f i ≤ ∑ i, paths G t i

omit [Fintype I] in
/-- Loss on row i caused by an earlier probe j. -/
def ordered (G : Graph I) (f : I → ℕ) (i j : I) : ℝ :=
  if f j < f i then G.q i j else 0

end
section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
/-- A probe scores one on its own row, minus its column of losses. -/
def gains (L : I → I → ℝ) (i j : I) : ℝ := (if i = j then 1 else 0) - L i j

end
section
variable {I : Type*} [Fintype I]
/-- Path weight multiplied by demand 1 + r at the starting vertex. -/
def loaded (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) : ℕ :=
  (1 + r i) + ∑ j, if _h : f j < f i then G.q i j * loaded G r f j else 0
termination_by f i

end
section
variable {I J : Type*} [Fintype I] [Fintype J]
/-- Number of occurrences scoring positively on row i. -/
def hits (g : I → J → ℝ) (w : J → ℕ) (i : I) : ℕ :=
  ∑ j, if 0 < g i j then w j else 0

end
/-- Every winning word pays at least the cost of some order. -/
def OrderLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j

/-- The hit bill dominates some ordered cost at independent prices c and thresholds r. -/
def PricedLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (r c : I → ℕ) (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

open scoped Classical
section
variable {I : Type u} [Fintype I]

/-- Least winning length over finite probe types in the vertex universe. -/
def integerDelay (G : Graph I) : ℕ :=
  sInf {n | ∃ (J : Type u) (_ : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ ∑ j, w j = n}

/-- Least total weight of increasing paths over all orders. -/
def pathMinimum (G : Graph I) : ℕ :=
  sInf {n | ∃ f : I → ℕ, Function.Injective f ∧ ∑ i, paths G f i = n}

/-- Theorem 1. The two minima agree. -/
theorem integerDelay_eq_pathMinimum (G : Graph I) : integerDelay G = pathMinimum G := by
  sorry

/-- Theorem 1. An ordered table attains the bound with unit scores.
Competitors may use any finite probe type in any universe. -/
theorem unrestricted_delay (G : Graph I) :
    ∃ f, Cheapest G f ∧ Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  sorry

/-- Universal order bound. -/
theorem unrestricted_order_lower : OrderLower.{u,v} := by
  sorry

/-- Corollary 6. Demands and prices may be varied independently. -/
theorem unrestricted_priced_lower : PricedLower.{u,v} := by
  sorry

/-- Theorem 2. If the full score beats every subset smaller than the demand,
some order on the active rows costs at most the number of positions. -/
theorem demand_order {I : Type u} {W : Type v} [Fintype I] [Fintype W]
    (G : Graph I) (g : I → W → ℝ) (X : Finset W) (S : Finset I) (D : I → ℕ)
    (hg : Legal G g) (pos : ∀ i ∈ S, 0 < D i)
    (room : ∀ i ∈ S, ∀ T ⊆ X, T.card < D i → ∑ w ∈ T, g i w < ∑ w ∈ X, g i w) :
    ∃ (f p : I → ℕ), Function.Injective f ∧
      (∀ i ∈ S, p i = 1 + ∑ k ∈ S, if f i < f k then G.q i k * p k else 0) ∧
      ∑ i ∈ S, D i * p i ≤ X.card := by
  sorry

end

section
variable {I : Type*} [Fintype I]

/-- The constant-weight formula of Section 7, including the case h = 1. -/
theorem constant_delay (G : Graph I) (h : ℕ) (hh : 1 ≤ h)
    (base : ∀ i j, i ≠ j → G.q i j = h-1) :
    integerDelay G = ∑ k ∈ range (Fintype.card I), h^k := by
  sorry

/-- The three-row example of Section 7. -/
theorem constant_delay_three (G : Graph I) (size : Fintype.card I = 3)
    (base : ∀ i j, i ≠ j → G.q i j = 2) : integerDelay G = 13 := by
  sorry

end

set_option linter.deprecated false
variable {I : Type u} {J : Type v} [Fintype J]

/-- Frequency of probe j in a nonempty word. -/
def empirical (w : J → ℕ) (j : J) : ℝ := (w j : ℝ) / (↑(∑ k, w k) : ℝ)

/-- Each tested empirical point misses at least one open half-space of the pair.
No separate cap or sign condition is assumed. -/
def EmpiricalExclusion (G : Graph I) (g : I → J → ℝ) : Prop :=
  ∀ i k, i ≠ k → ∀ w : J → ℕ, 0 < ∑ j, w j → (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * empirical w j) ≤ 0 ∨ (∑ j, g k j * empirical w j) ≤ 0

/-- In the empirical formulation the family of rows is nonempty. The optimum
is attained, and the lower bound holds on arbitrary finite simplices. -/
theorem empirical_delay [Fintype I] [Nonempty I] (G : Graph I) :
    (∃ f, Cheapest G f ∧ EmpiricalExclusion G (gains (ordered G f)) ∧
      (∑ i, paths G f i) = pathMinimum G ∧ 0 < pathMinimum G ∧
      empirical (paths G f) ∈ stdSimplex ℝ I ∧
      ∀ i, (∑ j, gains (ordered G f) i j * empirical (paths G f) j) =
        1 / (pathMinimum G : ℝ)) ∧
    ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), EmpiricalExclusion G g →
      ∀ w : J → ℕ, 0 < ∑ j, w j → (∀ i, 0 < ∑ j, g i j * empirical w j) →
        pathMinimum G ≤ ∑ j, w j := by
  sorry

end Replication.GraphMargin
end
