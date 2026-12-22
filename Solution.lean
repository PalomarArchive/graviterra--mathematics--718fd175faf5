module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration
public import TetraStereo.Engine.RingRotorSplitTransition
public import TetraStereo.Engine.RingRotorSplitWienerJoint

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
  have P : Wiener.Process ν ℱ B :=
    ⟨start, adapted, continuous, increments, independent⟩
  have h := SplitExit.two_scale_exponents hm hi hid hb hz hv ha hc hx hy
  dsimp only at h
  rw [← P.joint_mixture hc hx hy] at h
  simp only [upperTail, ← two_mul, Launch.Scheme.schedule_eq, haeq]
  exact h

end LangevinScale
