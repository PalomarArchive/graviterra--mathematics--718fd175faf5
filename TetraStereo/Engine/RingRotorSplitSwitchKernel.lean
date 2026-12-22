module

public import TetraStereo.Engine.RingRotorSplitSwitchDiscount
public import TetraStereo.Engine.RingRotorSplitPoissonKernel

@[expose] public section

/-! # The two eigenvalues of the time-discounted Brownian endpoint law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

variable [IsProbabilityMeasure μ]

theorem Process.discount_kernel (P : Process μ ℱ B) (hc : 0 < c) (hd : c ≤ d)
    (hk : 0 < k) (he : MeasurableSet[P.history c] E) :
    upMass μ B E k d + downMass μ B E k d =
      (cosh (k*c/2) / cosh (k*d/2))^2 * (upMass μ B E k c + downMass μ B E k c) ∧
    upMass μ B E k d - downMass μ B E k d =
      (sinh (k*c/2) / sinh (k*d/2))^2 * (upMass μ B E k c - downMass μ B E k c) := by
  refine weighted_kernel hc hd hk (P.discount_equation hc hd he k).1
    (fun x hx => (P.discount_equation hc hx.1 he k).2) ?_
  intro x hx
  simpa only [upMass_neg,downMass_neg,neg_mul,neg_neg,sub_neg_eq_add] using
    (P.discount_equation hc hx.1 he (-k)).2

assert_kernel_only Process.discount_kernel
end TetraStereo.Engine.RingSaddle.Wiener
