module

public import TetraStereo.Engine.RingRotorSplitSwitchMass
public import TetraStereo.Engine.RingRotorSplitExtremaDiscount

@[expose] public section

/-! # A discounted endpoint equation on every stopped event -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

theorem Process.factor_history (P : Process μ ℱ B) (k c : ℝ) :
    Measurable[P.history c] (Wiener.factor B k c) := by
  have ha : Measurable[P.history c] (topAt B c) :=
    fun _ hs => ⟨P.high_meas c hs,(P.seen_high c).known (P.range_stop c) hs⟩
  exact (measurable_const.mul ha).exp

theorem Process.rate_history (P : Process μ ℱ B) (k c : ℝ) :
    Measurable[P.history c] (rate B k c) := by
  have hm : Measurable[P.history c] (fun ω => Extrema.mark (track B ω) c) :=
    fun _ hs => ⟨P.mark_meas c hs,(P.seen_mark c).known (P.range_stop c) hs⟩
  exact (P.factor_history k c).mul hm

variable [IsProbabilityMeasure μ]

theorem Process.rate_mass (P : Process μ ℱ B) (hc : 0 < c) (hd : c ≤ d)
    (he : MeasurableSet[P.history c] E) (k : ℝ) :
    (∫ ω in E, rate B k c ω * terminal B k d ω ∂μ) = upMass μ B E k c := by
  have hb : ∀ᵐ ω ∂μ, |rate B k c ω| ≤ exp (|k| * c) :=
    P.path.mono fun _ hw => (Real.norm_eq_abs _).ge.trans (P.rate_le hw hc.le le_rfl k)
  rw [P.weighted_sample hc.le hd he k (P.rate_history k c) hb, ← P.paired_upMass hc E k]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [rate,Wiener.factor,pairedWeight]
  ring

theorem Process.discount_equation (P : Process μ ℱ B) (hc : 0 < c) (hd : c ≤ d)
    (he : MeasurableSet[P.history c] E) (k : ℝ) :
    IntervalIntegrable (upMass μ B E k) volume c d ∧
    upMass μ B E k d + exp (-(k*d))*downMass μ B E k d =
      upMass μ B E k c + exp (-(k*c))*downMass μ B E k c -
        k * ∫ z in c..d, upMass μ B E k z := by
  let L := fun z ω => rate B k z ω * terminal B k d ω
  have hi := P.rate_int hc hd k E
  have hl : ∀ z ∈ Icc c d, (∫ ω in E, L z ω ∂μ) = upMass μ B E k z :=
    fun _ hz => P.rate_mass (hc.trans_le hz.1) hz.2 (P.history_mono hz.1 _ he) k
  constructor
  · rw [intervalIntegrable_iff]
    apply hi.integral_prod_left.congr
    rw [uIoc_of_le hd]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hl z (Ioc_subset_Icc_self hz)
  have hf := intervalIntegral_integral_swap hi
  have hx : (∫ z in c..d, ∫ ω in E, L z ω ∂μ) = ∫ z in c..d, upMass μ B E k z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    exact hl
  have hj : Integrable (fun ω => ∫ z in c..d, L z ω) (μ.restrict E) := by
    simp_rw [intervalIntegral.integral_of_le hd]
    rw [uIoc_of_le hd] at hi
    exact hi.integral_prod_right
  have ha := P.weighted_sample hc.le hd he k (P.factor_history k c) (P.factor_bound hc k)
  have hq : Integrable (fun ω => Wiener.factor B k c ω * terminal B k d ω) (μ.restrict E) :=
    ((P.term_int (hc.le.trans hd) k).bdd_mul (P.factor_meas k c).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using P.factor_bound hc k :
        ∀ᵐ ω ∂μ, ‖Wiener.factor B k c ω‖ ≤ exp (|k| * c))).integrableOn
  rw [← P.paired_mass (hc.trans_le hd) E k, ← P.paired_mass hc E k, ← hx, hf]
  change _ = (∫ ω in E, Wiener.factor B k c ω * terminal B k c ω ∂μ) -
    k * ∫ ω in E, (∫ z in c..d, L z ω) ∂μ
  rw [← ha,← integral_const_mul,← integral_sub hq (hj.const_mul k)]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [P.factor_sub hc hd k] with ω hw
  change Wiener.factor B k d ω * terminal B k d ω = _
  simp only [hw,L,intervalIntegral.integral_mul_const]
  ring

assert_kernel_only Process.discount_equation
end TetraStereo.Engine.RingSaddle.Wiener
