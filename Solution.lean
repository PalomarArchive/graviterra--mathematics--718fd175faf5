module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.Filtration
public import TetraStereo.Engine.RingRotorSplitSwitchBrownian

/-!
# Conditional switching of the growing endpoint of a Brownian range

Use the continuous version of Brownian motion. Only nonnegative times enter
the range. A path extended constantly to negative times fits the time domain.
Independence from past information is expressed by testing against every
real random variable measurable at the earlier deterministic time.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace BrownianRange

/-- First time a value differs from some earlier value by at least the
prescribed range. On paths missing that range the real infimum defaults
to zero, and the stopping event below explicitly excludes those paths. -/
def firstHit (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ s ∈ Icc 0 t, c ≤ |f t - f s|}

/-- At first attainment of a positive range, one denotes its upper endpoint
and zero its lower endpoint. This records the incoming side of each turn. -/
def mark (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  if f (firstHit f c) = sSup (f '' Icc 0 (firstHit f c)) then 1 else 0

/-- Positive levels in the half-open interval [c,d) at which every
sufficiently close larger range has the opposite mark. -/
def turns (f : ℝ → ℝ) (c d : ℝ) : Set ℝ :=
  {x | x ∈ Ico c d ∧ 0 < x ∧ ∀ᶠ z in 𝓝[>] x, mark f z ≠ mark f x}

/-- An event in the original filtration stopped at first attainment of c.
For each nonnegative time t, the event restricted to paths which reach c
by t must be measurable at t. -/
def knownAt {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ m)
    (B : ℝ → Ω → ℝ) (c : ℝ) (E : Set Ω) : Prop :=
  MeasurableSet E ∧ ∀ t : ℝ, 0 ≤ t → MeasurableSet[ℱ t]
    (({ω | ∃ u, 0 ≤ u ∧ ∃ s ∈ Icc 0 u, c ≤ |B u ω - B s ω|} ∩
      {ω | firstHit (fun s => B s ω) c ≤ t}) ∩ E)

/-- The switch count has a version known at the terminal range. On one
event of probability one, every bounded interval of ranges away from
zero contains finitely many turns and the version counts them exactly.
For each pair of levels the count has the Poisson law of mean log(d/c)
even given the stopped past at c. The conditional law is stated by
intersecting with each past event, including those of probability zero.
At each fixed positive range the two marks have equal probability.
At a doubled range the probability of a different mark is three eighths. -/
theorem switching {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ m)
    (B : ℝ → Ω → ℝ)
    (start : ∀ ω, B 0 ω = 0)
    (adapted : ∀ t, 0 ≤ t → Measurable[ℱ t] (B t))
    (continuous : ∀ ω, Continuous (fun t => B t ω))
    (increments : ∀ s t, 0 ≤ s → s ≤ t →
      μ.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t-s).toNNReal)
    (independent : ∀ s t, 0 ≤ s → s ≤ t → ∀ Y : Ω → ℝ, Measurable[ℱ s] Y →
      IndepFun Y (fun ω => B t ω - B s ω) μ) :
    (∃ N : ℝ → ℝ → Ω → ℕ,
      (∀ c d : ℝ, 0 < c → c < d → ∀ k : ℕ, knownAt ℱ B d {ω | N c d ω = k}) ∧
      (∀ᵐ ω ∂μ, ∀ c d : ℝ, 0 < c → c < d →
        (turns (fun t => B t ω) c d).Finite ∧
        N c d ω = (turns (fun t => B t ω) c d).ncard)) ∧
    (∀ c d : ℝ, 0 < c → c < d → ∀ E : Set Ω, knownAt ℱ B c E → ∀ k : ℕ,
      μ.real (E ∩ {ω | (turns (fun t => B t ω) c d).ncard = k}) =
        μ.real E * (Real.exp (-Real.log (d/c)) * Real.log (d/c)^k / k.factorial)) ∧
    (∀ c : ℝ, 0 < c → ∀ y : ℝ, y = 0 ∨ y = 1 →
      μ.real {ω | mark (fun t => B t ω) c = y} = 1/2) ∧
    (∀ c : ℝ, 0 < c →
      μ.real {ω | mark (fun t => B t ω) c ≠ mark (fun t => B t ω) (2*c)} = 3/8) := by
  have P : TetraStereo.Engine.RingSaddle.Wiener.Process μ ℱ B :=
    ⟨start, adapted, continuous, increments, independent⟩
  refine ⟨⟨TetraStereo.Engine.RingSaddle.Wiener.turnsSeen B, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro c d hc hd k
    exact (P.sign_chain.count_meas hc hd) (measurableSet_singleton k)
  · filter_upwards [P.path, P.actual] with ω hpath hcount
    intro c d hc hd
    exact ⟨hpath.turns_finite hc hd.le, hcount c d hc hd⟩
  · intro c d hc hd E hE k
    exact P.turn_law hc hd E hE k
  · intro c hc y hy
    have hs : 2 * y - 1 = -1 ∨ 2 * y - 1 = 1 := by
      rcases hy with rfl | rfl <;> norm_num
    have law := P.fair_endpoint hc hs
    simp only [TetraStereo.Engine.RingSaddle.Wiener.orientation, sub_left_inj,
      mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)] at law
    exact law
  · intro c hc
    exact P.double hc

end BrownianRange
