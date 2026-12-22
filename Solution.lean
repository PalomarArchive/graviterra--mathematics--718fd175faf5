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
public import TetraStereo.Engine.RingRotorSplitAnalyticCountCylinder

@[expose] public section

set_option autoImplicit false
noncomputable section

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

/-- After n queries fix the n-th coefficient at the critical ratio of
the next query. Use a harmless positive default after the rule stops. -/
private def stage (A : Policy) (v : ℕ → ℝ) (hv : ∀ i, 0 < v i) : ℕ → ℕ → Pair
  | 0 => fun i => ⟨1, v i, one_pos, hv i⟩
  | n+1 =>
    let S := stage A v hv n
    let x := (A (history A (infoAt S 0) n)).getD ⟨1, one_pos⟩
    Function.update S n ⟨x.val * v n, v n, mul_pos x.property (hv n), hv n⟩

/-- Construct the infinite clock before invoking termination. Each finite
history is determined by as many coefficient pairs as there were rounds. -/
private theorem hide (A : Policy) (v : ℕ → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ T : ℕ → Pair, (∀ i, (T i).v = v i) ∧
      ∀ (n : ℕ) (U : ℕ → Pair), (∀ i < n, U i = T i) →
        history A (infoAt U 0) n = history A (infoAt T 0) n := by
  let T := fun i => stage A v hv (i+1) i
  have pre (n : ℕ) : ∀ i < n, stage A v hv n i = T i := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases h : i = n
      · subst i; rfl
      · rw [stage]
        simp only [Function.update_of_ne h]
        exact ih i (by omega)
  refine ⟨T, fun i => ?_, ?_⟩
  · simp [T, stage]
  intro n
  induction n with
  | zero => intro U _; rfl
  | succ n ih =>
    intro U hu
    have hp := ih _ (pre n)
    rw [history, history, ih U (fun i hi => hu i (by omega))]
    unfold advance
    cases hz : A (history A (infoAt T 0) n) with
    | none => rfl
    | some x =>
      have hc : critical (T (0+n)) = x.val := by
        simp only [zero_add, T, stage, Function.update_self, critical]
        rw [hp, hz]
        simp [(hv n).ne']
      have he := invisible_tail (S := T) (T := U) 0 n (by
        intro j hj
        simpa using (hu j (by omega)).symm)
      rw [hc] at he
      simp only [he]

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
  refine ⟨?_, fun _ _ hv _ ht hn => fewer hv ht hn,
    fun A _ _ hv hn => A.adaptive hv hn, fun A _ hv n S hS => A.cylinder hv n S hS, ?_⟩
  · intro m hm s hs hc
    refine ⟨fun _ h => samples hm h hs hc, ?_, ?_⟩
    · exact layout_exists hm (s := (Finset.univ : Finset s)) (by simpa using hc)
    · intro l _ hl
      exact ⟨smooth l (fun i : s => hs i.val i.property), hl.nonsingular hs⟩
  · intro A v hv stops
    obtain ⟨T, hT, hp⟩ := hide A v hv
    obtain ⟨n, hn⟩ := stops T hT
    exact ⟨T, n, hT, hn, hp n⟩

end InverseReadings
