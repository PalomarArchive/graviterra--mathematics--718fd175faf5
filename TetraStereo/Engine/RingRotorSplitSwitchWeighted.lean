module

public import TetraStereo.Engine.RingRotorSplitWienerLaplace
public import TetraStereo.Engine.RingRotorSplitSwitchHistory
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-! # Sampling an exponentially tilted path with a bounded past observable -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

theorem Process.term_history (P : Process μ ℱ B) (c k : ℝ) :
    Measurable[P.history c] (terminal B k c) := by
  have ht : Measurable[P.history c] (time B c) :=
    fun _ ha => ⟨P.time_meas c ha,(P.range_stop c).seen.known (P.range_stop c) ha⟩
  have hv : Measurable[P.history c] (fun ω => B (time B c ω) ω) :=
    fun _ ha => ⟨P.value_meas c ha,(P.seen_value (P.range_stop c)).known (P.range_stop c) ha⟩
  exact continuous_exp.measurable.comp ((measurable_const.mul hv).sub
    ((ht.mul measurable_const).div_const _))

variable [IsProbabilityMeasure μ]

theorem Process.term_sample (P : Process μ ℱ B) (hc : 0 ≤ c) (hd : c ≤ d)
    (he : MeasurableSet[P.history c] E) (k : ℝ) :
    (∫ ω in E, terminal B k c ω ∂μ) = ∫ ω in E, terminal B k d ω ∂μ := by
  have hd' := hc.trans hd
  exact (P.weight_fair k).nested (P.range_stop c) (P.range_stop d) (P.range_before hd)
    he.2 (P.arrival hd') (show 0 < exp (|k| * d)+1 by positivity)
    (fun _ => Eventually.of_forall fun ω => (weight_le k
      ((P.range_stop d).cap_mem (by positivity) ω).1
      (P.range_bound hd' (by positivity) ω)).trans_lt (lt_add_one _))
    (fun _ => Eventually.of_forall fun ω => (weight_le k
      ((P.range_stop c).cap_mem (by positivity) ω).1
      ((P.range_bound hc (by positivity) ω).trans hd)).trans_lt (lt_add_one _))


theorem Process.weighted_sample (P : Process μ ℱ B) (hc : 0 ≤ c) (hd : c ≤ d)
    (he : MeasurableSet[P.history c] E) (k : ℝ) {X : Ω → ℝ} {R : ℝ}
    (hx : Measurable[P.history c] X) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ R) :
    (∫ ω in E, X ω * terminal B k d ω ∂μ) = ∫ ω in E, X ω * terminal B k c ω ∂μ := by
  have hi := P.term_int (hc.trans hd) k
  have ht := ae_eq_condExp_of_forall_setIntegral_eq (P.history_sub c) hi
    (fun _ _ _ => (P.term_int hc k).integrableOn)
    (fun _ hs _ => P.term_sample hc hd hs k)
    (P.term_history c k).stronglyMeasurable.aestronglyMeasurable
  have hz : Integrable (X * terminal B k d) μ :=
    hi.bdd_mul (hx.mono (P.history_sub _) le_rfl).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ R)
  refine (setIntegral_condExp (P.history_sub c) hz he).symm.trans (integral_congr_ae ?_)
  apply ae_restrict_of_ae
  exact (condExp_mul_of_stronglyMeasurable_left hx.stronglyMeasurable hz hi).trans
    ((EventuallyEq.refl _ X).mul ht.symm)

assert_kernel_only Process.weighted_sample
end TetraStereo.Engine.RingSaddle.Wiener
