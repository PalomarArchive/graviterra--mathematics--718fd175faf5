module

public import TetraStereo.Engine.RingRotorSplitSwitchTransform
public import TetraStereo.Engine.RingRotorSplitWienerProductEvent
public import TetraStereo.Engine.RingRotorSplitExtremaTransferForecast
public import TetraStereo.Engine.RingRotorSplitPoissonRetention

@[expose] public section

/-! # Brownian time prediction from the endpoint curve

The only probabilistic input is the process. The conditional transforms
for both times are consequences of deterministic range sampling.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

open Clock Predict
variable [IsProbabilityMeasure μ] {C : ℝ}

theorem Process.earlier_event (P : Process μ ℱ B) (hc : 0 < C) :
    EventLaw μ B C (earlier B C) 0 :=
  P.early_event hc (fun _ hq => P.completion_cylinders hq.1)

theorem Process.switch_forecasts (P : Process μ ℱ B) (hc : 0 < C) :
    let Q := quadratic (ranges B C)
    let L := Predict.launch C Q (bit (endingHigh B C))
    Predict.Forecast μ (switchData B C) (time B C) (Predict.cert C Q) ∧
    Predict.Forecast μ (switchData B C) (earlier B C) (Predict.early Q) ∧
    Predict.Forecast μ (switchData B C) (maximumTime B C) L ∧
    (∫ ω, time B C ω ^ 2 ∂μ) = C^4/3 ∧
    (∫ ω, earlier B C ω ^ 2 ∂μ) = C^4/15 ∧
    (∫ ω, maximumTime B C ω ^ 2 ∂μ) = C^4/5 ∧
    Predict.gain μ (time B C) (Predict.cert C Q) = 1/3 ∧
    Predict.gain μ (earlier B C) (Predict.early Q) = 5/7 ∧
    Predict.gain μ (maximumTime B C) L = 5/8 := by
  exact P.prediction hc ((P.transforms hc (P.completion_event hc) (P.earlier_event hc)).1)
    ((P.transforms hc (P.completion_event hc) (P.earlier_event hc)).2)

theorem Process.curve_forecasts (P : Process μ ℱ B) (hc : 0 < C) :
    let Q := quadratic (ranges B C)
    ∃ a b c : Ω → ℝ, Predict.cert C Q =ᵐ[μ] a ∧ Predict.early Q =ᵐ[μ] b ∧
      Predict.launch C Q (bit (endingHigh B C)) =ᵐ[μ] c ∧
      Forecast μ (curveData B C) (time B C) a ∧
      Forecast μ (curveData B C) (earlier B C) b ∧
      Forecast μ (curveData B C) (maximumTime B C) c ∧
      Predict.gain μ (time B C) a = 1/3 ∧
      Predict.gain μ (earlier B C) b = 5/7 ∧
      Predict.gain μ (maximumTime B C) c = 5/8 := by
  exact P.curve_prediction hc ((P.events_iff hc _ _).mpr (P.completion_event hc))
    ((P.events_iff hc _ _).mpr (P.earlier_event hc))

assert_kernel_only Process.earlier_event
assert_kernel_only Process.switch_forecasts
assert_kernel_only Process.curve_forecasts
end TetraStereo.Engine.RingSaddle.Wiener
