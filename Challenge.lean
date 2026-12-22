module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration

/-!
# Two noise scales and two Brownian range maxima

The revealed schedule fixes the scalar split Langevin observation law.
The first drift length is the ratio times the second length. Each frame
uses fresh, independent standard normal innovations for the thermostat
and the extra displacement. Only the positions after the steps are saved.
The parameter d is initial velocity divided by the thermostat noise scale.
The known scheme may depend on the realization of the schedule space,
with a common thermostat multiplier. This includes fixing the total
drift length h by taking the second length to be h divided by one
plus the realized ratio.
The schedule law governs the outer probability over log information.
The limiting Brownian law may live on a separate probability space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetraStereo.Engine.RingSaddle

namespace Bridge

/-- Backward update of the coefficient of the quadratic term in the
log likelihood from a tail coefficient x and a first row (r,e). -/
def step (a e r x : ℝ) : ℝ :=
  ((r + a)^2 + (r^2 + e * a^2) * x) / (1 + e + e * x)

/-- Coefficient of minus half the squared parameter in the log likelihood. -/
def precision (a : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (r,e) :: xs => step a e r (precision a xs)

end Bridge

namespace SplitExit

/-- Chronological list of the first n log drift ratios. -/
def word (x : ℕ → ℝ) (n : ℕ) := (List.range n).map x

end SplitExit

namespace Launch

open Bridge

/-- Paired thermostat and displacement innovations, indexed from zero. -/
abbrev Bath := ℕ → ℝ × ℝ

/-- Sequence of saved scalar observations, zero after a finite horizon. -/
abbrev Record := ℕ → ℝ

/-- Rows give the drift ratio and the variance of the normalized displacement. -/
abbrev Schedule := List (ℝ × ℝ)

/-- Prepend one entry to a sequence. -/
def push {T : Type} (x : T) (xs : ℕ → T) : ℕ → T
  | 0 => x
  | n+1 => xs n

/-- Drop the first entry of a sequence. -/
def rest {T : Type} (xs : ℕ → T) := fun i => xs (i+1)

/-- Place a pair of innovations before the remaining sequence. -/
def join (p : (ℝ × ℝ) × Bath) : Bath := push p.1 p.2

/-- Standard real Gaussian law. -/
abbrev normal := gaussianReal 0 1

/-- Product of n pairs of independent standard normals padded by zeros. -/
def bath : ℕ → Measure Bath
  | 0 => Measure.dirac 0
  | n+1 => ((normal.prod normal).prod (bath n)).map join

/-- Coefficient of the remaining observations in the score at zero. -/
def β (a e r x : ℝ) := (a*e-r)/(1+e+e*x)

/-- Coefficient of the current adjusted observation in the score at zero. -/
def k (a e r x : ℝ) := (r+a+r*x)/(1+e+e*x)

/-- Linear statistic on the sequence of force-corrected displacements. -/
def score (a : ℝ) : Schedule → Record → ℝ
  | [], _ => 0
  | (r,e)::xs, y => k a e r (precision a xs) * y 0 +
    β a e r (precision a xs) * score a xs (rest y)

/-- Gaussian likelihood ratio at parameter d relative to zero,
with quadratic coefficient j and linear statistic s. -/
def tilt (d j s : ℝ) := ENNReal.ofReal (Real.exp (d*s - d^2*j/2))

/-- Thermostat multiplier a, noise scale σ, second drift lengths b
and known Borel velocity kicks f and g before and after each step. -/
structure Scheme where
  a : ℝ
  σ : ℝ
  b : ℕ → ℝ
  f : ℕ → ℝ → ℝ
  g : ℕ → ℝ → ℝ
  σpos : 0 < σ
  bpos : ∀ i, 0 < b i
  fmeas : ∀ i, Measurable (f i)
  gmeas : ∀ i, Measurable (g i)

namespace Scheme
variable (M : Scheme)

/-- Positions observed from row i onward, starting at position q
and velocity v. The initial position is known and omitted. -/
def trajectory : Schedule → ℕ → ℝ → ℝ → Bath → Record
  | [], _, _, _, _ => 0
  | (r,e)::xs, i, q, v, ω =>
    let w₀ := v + M.f i q
    let t := M.a*w₀ + M.σ*(ω 0).1
    let p := q + r*M.b i*w₀ + M.b i*t + M.b i*M.σ*Real.sqrt e*(ω 0).2
    push p (trajectory xs (i+1) p (t+M.g i p) (rest ω))

/-- Update the velocity contribution of the known forces at position p. -/
def advance (i : ℕ) (c p : ℝ) := M.a*c + M.g i p + M.f (i+1) p

/-- Reconstruct the position record from normalized displacements.
This inverse and the adjustment below share a compiled pattern matcher. -/
def restore : Schedule → ℕ → ℝ → ℝ → Record → Record
  | [], _, _, _, _ => 0
  | (r,_)::xs, i, q, c, y =>
    let p := q + M.b i * (M.σ * y 0 + (r+M.a)*c)
    push p (restore xs (i+1) p (M.advance i c p) (rest y))

/-- Convert observed positions into normalized displacements, removing
the force contribution recursively. -/
def adjust : Schedule → ℕ → ℝ → ℝ → Record → Record
  | [], _, _, _, _ => 0
  | (r,_)::xs, i, q, c, y =>
    push (((y 0-q)/M.b i - (r+M.a)*c)/M.σ)
      (adjust xs (i+1) (y 0) (M.advance i c (y 0)) (rest y))

/-- Distribution of the observed positions at scaled launch velocity d. -/
def positions (xs : Schedule) (q d : ℝ) :=
  (bath xs.length).map (M.trajectory xs 0 q (M.σ*d))

/-- Score at parameter zero as a function of the actual position record. -/
def statistic (xs : Schedule) (q : ℝ) : Record → ℝ :=
  score M.a xs ∘ M.adjust xs 0 q (M.f 0 q)

/-- Integrated squared derivative at d of the log likelihood for the
fixed-schedule position experiment. -/
def information (xs : Schedule) (q d : ℝ) :=
  ∫ y, (deriv (fun b => Real.log
    (tilt b (precision M.a xs) (M.statistic xs q y)).toReal) d)^2 ∂M.positions xs q d

variable (q d : ℝ)

/-- Information from n steps with log ratios x and extra normalized
displacement standard deviation exp(-L). -/
def prefixInfo (L : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  M.information ((SplitExit.word x n).map fun y => (Real.exp y, (Real.exp (-L))^2)) q d

/-- A finite horizon selects a prefix. The full record takes the
supremum of the finite information values. -/
def scheduleInfo (L : ℝ) (x : ℕ → ℝ) : Option ℕ → ℝ
  | none => ⨆ n, M.prefixInfo q d L x n
  | some n => M.prefixInfo q d L x n

end Scheme
end Launch
end TetraStereo.Engine.RingSaddle

namespace LangevinScale

open TetraStereo.Engine.RingSaddle

/-- Upper-rectangle probability for the two normalized log information
values. The same revealed schedule and horizon are used at both scales. -/
def upperTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (M : Ω → Launch.Scheme) (q d L D : ℝ) (N : Option ℕ) (x y : ℝ) : ℝ :=
  μ.real {ω | x < Real.log ((M ω).scheduleInfo q d L (fun i => X i ω) N) / (L + L) ∧
    y < Real.log ((M ω).scheduleInfo q d D (fun i => X i ω) N) / (D + D)}

/-- Running maximum at the first time the path's range reaches r.
Only nonnegative times enter. The infimum defaults to zero on paths
never attaining the range, a null event in the Brownian model. -/
def stoppedMax (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup (f '' Icc 0 (sInf {t : ℝ | 0 ≤ t ∧ ∃ s ∈ Icc 0 t, r ≤ |f t - f s|}))

/-- For bounded centered iid log ratios of positive variance, the joint
upper tail at log noise scales L and cL tends to the corresponding
probability for one Brownian motion observed at ranges 1 and c. This
holds for the full record and for any common deterministic horizon
growing faster than the square of L. -/
theorem two_scale {Ω Ξ : Type*} [MeasurableSpace Ω] [m : MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (K : ℝ) (hb : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ)
    (M : Ω → Launch.Scheme) (a : ℝ) (ha : 0 ≤ a)
    (haeq : ∀ ω, (M ω).a = a) (q d : ℝ)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (ℱ : Filtration ℝ m)
    (B : ℝ → Ξ → ℝ)
    (start : ∀ ω, B 0 ω = 0)
    (adapted : ∀ t, 0 ≤ t → Measurable[ℱ t] (B t))
    (continuous : ∀ ω, Continuous (fun t => B t ω))
    (increments : ∀ s t, 0 ≤ s → s ≤ t →
      ν.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t-s).toNNReal)
    (independent : ∀ s t, 0 ≤ s → s ≤ t → ∀ Y : Ξ → ℝ, Measurable[ℱ s] Y →
      IndepFun Y (fun ω => B t ω - B s ω) ν)
    (c x y : ℝ) (hc : 1 < c) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    let limit := ν.real {ω | x < stoppedMax (fun t => B t ω) 1 ∧
      y < stoppedMax (fun t => B t ω) c / c}
    Tendsto (fun L => upperTail μ X M q d L (c*L) none x y) atTop (𝓝 limit) ∧
    ∀ n : ℝ → ℕ, Tendsto (fun L => (n L:ℝ)/L^2) atTop atTop →
      Tendsto (fun L => upperTail μ X M q d L (c*L) (some (n L)) x y) atTop (𝓝 limit) := by
  sorry

end LangevinScale
