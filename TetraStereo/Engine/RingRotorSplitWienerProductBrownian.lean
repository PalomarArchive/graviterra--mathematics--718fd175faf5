module

public import TetraStereo.Engine.RingRotorSplitWienerProductRates
public import TetraStereo.Engine.RingRotorSplitPoissonBrownian

@[expose] public section

/-!
# Infinite products on actual turns of a Brownian path

The exceptional set depends only on the terminal range, not on the
Laplace parameter or the extra deterministic range. The product over the
set of turns agrees with convergence in their descending enumeration.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

theorem Process.summable_turns (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, Summable (fun i => (ranges B C ω i)^2) := by
  filter_upwards [(P.restart hc).sums (Or.inl rfl)] with ω hw
  simpa only [pow_one] using hw.summable

theorem Process.lap_ranges (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, 0 < s → ∀ D : ℝ,
      lap (rates D (ranges B C) ω) s =
        rangeFactor (√(2*s)) D * ∏' n, rangeFactor (√(2*s)) (ranges B C ω n) := by
  filter_upwards [P.summable_turns hc] with ω hw
  exact fun _ hs D => lap_rates hw hs D

theorem Process.tendsto_lap_ranges (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, 0 < s → ∀ D : ℝ,
      Tendsto (fun m : ℕ => rangeFactor (√(2*s)) D *
        ∏ n ∈ Finset.range m, rangeFactor (√(2*s)) (ranges B C ω n)) atTop
        (𝓝 (lap (rates D (ranges B C) ω) s)) := by
  filter_upwards [P.summable_turns hc] with ω hw
  exact fun _ hs D => tendsto_lap_rates hw hs D

theorem Process.lap_turns (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, 0 < s → ∀ D : ℝ,
      lap (rates D (ranges B C) ω) s = rangeFactor (√(2*s)) D *
        ∏' r : Extrema.turns (track B ω) 0 C, rangeFactor (√(2*s)) r := by
  filter_upwards [P.lap_ranges hc,P.enumeration hc,(P.restart hc).valid hc] with ω hw he hv
  intro s hs D
  rw [hw s hs D,← he,tprod_range _ hv.ordered.injective]

theorem Process.lap_completion (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, 0 < s →
      lap (rates C (ranges B C) ω) s = (√(2*s)*C/sinh (√(2*s)*C)) *
        lap (rates 0 (ranges B C) ω) s := by
  filter_upwards [P.lap_ranges hc] with ω hw
  intro s hs
  rw [hw s hs C,hw s hs 0,rangeFactor_zero,one_mul,rangeFactor_of_pos (by positivity) hc]

assert_kernel_only Process.lap_ranges
assert_kernel_only Process.tendsto_lap_ranges
assert_kernel_only Process.lap_turns
assert_kernel_only Process.lap_completion
end TetraStereo.Engine.RingSaddle.Wiener
