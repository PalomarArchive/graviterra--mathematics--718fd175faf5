module

public import Mathlib.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sharp number of information readings

A clock is a list of positive coefficient pairs. A reading at a chosen positive
variance evaluates the split Langevin information recursion. The observable
parameters are both coefficients at every step before the last, then the sum
at the last step. Each pair is scaled independently on the logarithmic scale,
with one common factor at the last step preserving its ratio.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TetraStereo.Engine.RingSaddle

namespace Bridge
def step (a e r x : ℝ) : ℝ :=
  ((r + a)^2 + (r^2 + e * a^2) * x) / (1 + e + e * x)
end Bridge

namespace Inverse
open Bridge

@[ext] structure Pair where
  u : ℝ
  v : ℝ
  hu : 0 < u
  hv : 0 < v

abbrev Curve := ℝ → ℝ
def add (p : Pair) (W : Curve) (x : ℝ) := step p.v x p.u (W x)
def total (p : Pair) := p.u + p.v

def record : List Pair → Curve
  | [] => fun _ => 0
  | p :: l => add p (record l)

/-- Retain every pair, replacing just the last by (sum,0). -/
def code : List Pair → List (ℝ × ℝ)
  | [] => []
  | [p] => [(total p,0)]
  | p :: q :: l => (p.u,p.v) :: code (q :: l)

def window (S : ℕ → Pair) : ℕ → ℕ → Curve
  | _, 0 => fun _ => 0
  | i, n+1 => add (S i) (window S (i+1) n)
def infoAt (S : ℕ → Pair) (i : ℕ) (x : ℝ) := ⨆ n : ℕ, window S i n x

namespace Count

structure Label (ι : Type*) where
  p : Pair
  i : ι
  j : ι

variable {ι : Type*}

def base (l : List (Label ι)) := l.map Label.p

def Label.move (y : ι → ℝ) (a : Label ι) : Pair :=
  ⟨a.p.u * Real.exp (y a.i), a.p.v * Real.exp (y a.j),
    mul_pos a.p.hu (Real.exp_pos _), mul_pos a.p.hv (Real.exp_pos _)⟩

def move (l : List (Label ι)) (y : ι → ℝ) := l.map (Label.move y)
def readings (l : List (Label ι)) (X : ι → ℝ) (y : ι → ℝ) (i : ι) :=
  record (move l y) (X i)

variable [DecidableEq ι]

/-- Each earlier pair uses two fresh labels. The final pair uses one shared label. -/
inductive Layout : List (Label ι) → Finset ι → Prop
  | last (p : Pair) (i : ι) : Layout [⟨p,i,i⟩] {i}
  | more (a : Label ι) {l : List (Label ι)} {s : Finset ι}
      (hi : a.i ∈ s) (hj : a.j ∈ s.erase a.i)
      (tail : Layout l ((s.erase a.i).erase a.j)) : Layout (a::l) s

/-- A well-founded deterministic decision tree. The answer at a node selects
the next subtree, with no continuity or measurability requirement. -/
inductive Strategy where
  | stop
  | query (x : ℝ) (hx : 0 < x) (next : ℝ → Strategy)

namespace Strategy
def trace (K : Curve) : Strategy → List (ℝ × ℝ)
  | stop => []
  | query x _ next => (x,K x) :: trace K (next (K x))

def panel (K : Curve) (S : Strategy) := ((trace K S).map Prod.fst).toFinset

end Strategy
end Count
end Inverse
end TetraStereo.Engine.RingSaddle

namespace InverseReadings

open TetraStereo.Engine.RingSaddle.Inverse
open TetraStereo.Engine.RingSaddle.Inverse.Count
open TetraStereo.Engine.RingSaddle.Inverse.Count.Strategy

/-- A deterministic rule inspects the history, most recent reading first.
None means stop. A query may depend arbitrarily on the previous answers. -/
abbrev Policy := List (ℝ × ℝ) → Option {x : ℝ // 0 < x}

def advance (A : Policy) (K : Curve) (h : List (ℝ × ℝ)) :=
  match A h with
  | none => h
  | some x => (x.val, K x.val) :: h

def history (A : Policy) (K : Curve) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | n+1 => advance A K (history A K n)

/-- The exact panel size, nonsingularity in log coordinates, ambiguity on
every shorter adaptive transcript and erasure of an infinite tail. -/
theorem sharp_count :
    (∀ (m : List Pair), m ≠ [] → ∀ s : Finset ℝ, (∀ x ∈ s, 0 < x) →
      s.card = 2 * m.length - 1 →
        (∀ n : List Pair, n.length = m.length →
          ((∀ x ∈ s, record m x = record n x) ↔ code m = code n)) ∧
        (∃ l : List (Label s), base l = m ∧ Layout l Finset.univ) ∧
        (∀ l : List (Label s), base l = m → Layout l Finset.univ →
          ContDiff ℝ 1 (readings l Subtype.val) ∧
          Function.Bijective (fderiv ℝ (readings l Subtype.val) 0))) ∧
    (∀ (m : List Pair) (c : ℝ), (∀ p ∈ m, p.v < c) →
      ∀ t : Finset ℝ, (∀ x ∈ t, 0 < x) → t.card < 2 * m.length - 1 →
        ∃ n : List Pair, n.length = m.length ∧ (∀ p ∈ n, p.v < c) ∧
          (∀ x ∈ t, record n x = record m x) ∧ code n ≠ code m) ∧
    (∀ (A : Strategy) (m : List Pair) (c : ℝ), (∀ p ∈ m, p.v < c) →
      (panel (record m) A).card < 2 * m.length - 1 →
        ∃ n : List Pair, n.length = m.length ∧ (∀ p ∈ n, p.v < c) ∧
          trace (record n) A = trace (record m) A ∧ code n ≠ code m) ∧
    (∀ (A : Strategy) (v : ℕ → ℝ), (∀ i, 0 < v i) →
      ∀ (n : ℕ) (S : ℕ → Pair), (∀ i, (S i).v = v i) →
        ∃ (m : ℕ) (T : ℕ → Pair), n ≤ m ∧ (∀ i, (T i).v = v i) ∧
          (∀ i < n, T i = S i) ∧ ∀ U : ℕ → Pair, (∀ i < m, U i = T i) →
            trace (infoAt U 0) A = trace (infoAt T 0) A) ∧
    (∀ (A : Policy) (v : ℕ → ℝ), (∀ i, 0 < v i) →
      (∀ S : ℕ → Pair, (∀ i, (S i).v = v i) →
        ∃ n, A (history A (infoAt S 0) n) = none) →
      ∃ (T : ℕ → Pair) (n : ℕ), (∀ i, (T i).v = v i) ∧
        A (history A (infoAt T 0) n) = none ∧
        ∀ U : ℕ → Pair, (∀ i < n, U i = T i) →
          history A (infoAt U 0) n = history A (infoAt T 0) n) := by
  sorry

end InverseReadings
