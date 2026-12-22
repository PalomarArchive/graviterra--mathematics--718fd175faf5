module

public import TetraStereo.KernelOnly
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Squared-error prediction from Brownian switch data

The stochastic inputs are explicit. The conditional first moments are
specified against every square-integrable test of the observation.
The moment identities used below are hypotheses, not a construction of
Brownian motion, the Poisson turns or their conditional time transforms.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Predict
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {G R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {T P H : Ω → ℝ}

/-- The observed sigma field G may be smaller than the full sample field. -/
structure Forecast (μ : Measure Ω) (G : MeasurableSpace Ω) (T P : Ω → ℝ) : Prop where
  subfield : G ≤ mΩ
  target : MemLp T 2 μ
  pred : MemLp P 2 μ
  seen : StronglyMeasurable[G] P
  tested : ∀ h : Ω → ℝ, StronglyMeasurable[G] h → MemLp h 2 μ →
    (∫ ω, (T ω - P ω) * h ω ∂μ) = 0

def risk (μ : Measure Ω) (T P : Ω → ℝ) := ∫ ω, (T ω - P ω)^2 ∂μ

namespace Forecast

theorem pythagoras (h : Forecast μ G T P)
    (hs : StronglyMeasurable[G] H) (hH : MemLp H 2 μ) :
    risk μ T H = risk μ T P + risk μ P H := by
  have ha : Integrable (fun ω => (T ω - P ω)^2) μ := (h.target.sub h.pred).integrable_sq
  have hb : Integrable (fun ω => (P ω - H ω)^2) μ := (h.pred.sub hH).integrable_sq
  have hc : Integrable (fun ω => (T ω - P ω) * (P ω - H ω)) μ :=
    (h.target.sub h.pred).integrable_mul (h.pred.sub hH)
  have hz := h.tested (P-H) (h.seen.sub hs) (h.pred.sub hH)
  simp only [Pi.sub_apply] at hz
  have he (ω : Ω) : (T ω - H ω)^2 = (T ω - P ω)^2 + (P ω - H ω)^2 +
      2 * ((T ω - P ω) * (P ω - H ω)) := by ring
  unfold risk
  simp only [he]
  have hab : Integrable (fun ω => (T ω - P ω)^2 + (P ω - H ω)^2) μ := ha.add hb
  rw [integral_add hab (hc.const_mul 2),integral_add ha hb,integral_const_mul,hz]
  ring

theorem optimal (h : Forecast μ G T P)
    (hs : StronglyMeasurable[G] H) (hH : MemLp H 2 μ) :
    risk μ T P ≤ risk μ T H := by
  rw [h.pythagoras hs hH]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem unique (h : Forecast μ G T P)
    (hs : StronglyMeasurable[G] H) (hH : MemLp H 2 μ)
    (he : risk μ T H = risk μ T P) : H =ᵐ[μ] P := by
  rw [h.pythagoras hs hH,add_eq_left] at he
  have hz : (fun ω => (P ω - H ω)^2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (h.pred.sub hH).integrable_sq).mp he
  filter_upwards [hz] with ω hω
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hω)).symm

variable [IsProbabilityMeasure μ]

theorem same_mean (h : Forecast μ G T P) :
    (∫ ω, T ω ∂μ) = ∫ ω, P ω ∂μ := by
  have hz := h.tested (fun _ => 1) stronglyMeasurable_const (memLp_const _)
  simp only [mul_one,integral_sub (h.target.integrable (by norm_num))
    (h.pred.integrable (by norm_num))] at hz
  exact sub_eq_zero.mp hz

theorem variance_split (h : Forecast μ G T P) :
    variance T μ = risk μ T P + variance P μ := by
  have he := h.pythagoras (H := fun _ => ∫ ω, T ω ∂μ) stronglyMeasurable_const (memLp_const _)
  rw [variance_eq_integral h.target.aemeasurable,variance_eq_integral h.pred.aemeasurable]
  unfold risk at *
  rw [h.same_mean] at he ⊢
  exact he

end Forecast

/-- Switch-square sum Q and final bit I. The mixed moment replaces any
need for an assumption of full independence. -/
structure TurnMoments (μ : Measure Ω) (C : ℝ) (Q I : Ω → ℝ) : Prop where
  positive : 0 < C
  q2 : MemLp Q 2 μ
  i2 : MemLp I 2 μ
  qmean : (∫ ω, Q ω ∂μ) = C^2/2
  qsquare : (∫ ω, Q ω^2 ∂μ) = C^4/2
  imean : (∫ ω, I ω ∂μ) = 1/2
  bit : ∀ᵐ ω ∂μ, I ω ^ 2 = I ω
  mixed : (∫ ω, I ω * Q ω ∂μ) = C^2/4

def cert (C : ℝ) (Q : Ω → ℝ) (ω : Ω) := (1/3 : ℝ) * (C^2 + Q ω)
def early (Q : Ω → ℝ) (ω : Ω) := (1/3 : ℝ) * Q ω
def launch (C : ℝ) (Q I : Ω → ℝ) (ω : Ω) := (1/3 : ℝ) * (C^2 * I ω + Q ω)

variable {C : ℝ} {Q I : Ω → ℝ} [IsProbabilityMeasure μ]

theorem raw_variance (h : MemLp T 2 μ) :
    variance T μ = (∫ ω, T ω^2 ∂μ) - (∫ ω, T ω ∂μ)^2 := variance_eq_sub h

theorem TurnMoments.varQ (h : TurnMoments μ C Q I) : variance Q μ = C^4/4 := by
  rw [raw_variance h.q2,h.qsquare,h.qmean]
  ring

theorem TurnMoments.varI (h : TurnMoments μ C Q I) : variance I μ = 1/4 := by
  rw [raw_variance h.i2,integral_congr_ae h.bit,h.imean]
  norm_num

theorem TurnMoments.cov (h : TurnMoments μ C Q I) : covariance I Q μ = 0 := by
  rw [covariance_eq_sub h.i2 h.q2]
  change (∫ ω, I ω * Q ω ∂μ) - (∫ ω, I ω ∂μ) * (∫ ω, Q ω ∂μ) = 0
  rw [h.mixed,h.imean,h.qmean]
  ring

theorem TurnMoments.cert_var (h : TurnMoments μ C Q I) :
    variance (cert C Q) μ = C^4/36 := by
  unfold cert
  rw [variance_const_mul,variance_const_add h.q2.aestronglyMeasurable,h.varQ]
  ring

theorem TurnMoments.early_var (h : TurnMoments μ C Q I) :
    variance (early Q) μ = C^4/36 := by
  unfold early
  rw [variance_const_mul,h.varQ]
  ring

theorem TurnMoments.launch_var (h : TurnMoments μ C Q I) :
    variance (launch C Q I) μ = C^4/18 := by
  unfold launch
  rw [variance_const_mul,variance_fun_add (h.i2.const_mul _) h.q2,
    covariance_const_mul_left,h.cov,variance_const_mul,h.varI,h.varQ]
  ring

theorem TurnMoments.cert_mean (h : TurnMoments μ C Q I) :
    (∫ ω, cert C Q ω ∂μ) = C^2/2 := by
  unfold cert
  rw [integral_const_mul,integral_add (integrable_const _) (h.q2.integrable (by norm_num)),
    integral_const,h.qmean]
  simp
  ring

omit [IsProbabilityMeasure μ] in
theorem TurnMoments.early_mean (h : TurnMoments μ C Q I) :
    (∫ ω, early Q ω ∂μ) = C^2/6 := by
  unfold early
  rw [integral_const_mul,h.qmean]
  ring

theorem TurnMoments.launch_mean (h : TurnMoments μ C Q I) :
    (∫ ω, launch C Q I ω ∂μ) = C^2/3 := by
  unfold launch
  rw [integral_const_mul,integral_add ((h.i2.const_mul _).integrable (by norm_num))
    (h.q2.integrable (by norm_num)),integral_const_mul,h.imean,h.qmean]
  ring

/-- The baseline predictor is the unconditional mean. The displayed ratio
is the actual fractional reduction in squared error relative to that baseline. -/
def gain (μ : Measure Ω) (T P : Ω → ℝ) :=
  (variance T μ - risk μ T P) / variance T μ

theorem Forecast.gain_eq (h : Forecast μ G T P) :
    gain μ T P = variance P μ / variance T μ := by
  unfold gain
  rw [show variance T μ - risk μ T P = variance P μ by linarith [h.variance_split]]

/-- Raw second moments of the times are supplied separately from the
conditional first moments. The two earlier forecasts may use just the
turn field R. For the maximum time the field G includes the last slope. -/
theorem fractions {U X : Ω → ℝ}
    (h : TurnMoments μ C Q I)
    (ht : Forecast μ R T (cert C Q)) (hu : Forecast μ R U (early Q))
    (hx : Forecast μ G X (launch C Q I))
    (ht₂ : (∫ ω, T ω^2 ∂μ) = C^4/3)
    (hu₂ : (∫ ω, U ω^2 ∂μ) = C^4/15)
    (hx₂ : (∫ ω, X ω^2 ∂μ) = C^4/5) :
    gain μ T (cert C Q) = 1/3 ∧
    gain μ U (early Q) = 5/7 ∧
    gain μ X (launch C Q I) = 5/8 := by
  have hp := h.positive
  have vt : variance T μ = C^4/12 := by
    rw [raw_variance ht.target,ht₂,ht.same_mean,h.cert_mean]
    ring
  have vu : variance U μ = 7*C^4/180 := by
    rw [raw_variance hu.target,hu₂,hu.same_mean,h.early_mean]
    ring
  have vx : variance X μ = 4*C^4/45 := by
    rw [raw_variance hx.target,hx₂,hx.same_mean,h.launch_mean]
    ring
  rw [ht.gain_eq,hu.gain_eq,hx.gain_eq,h.cert_var,h.early_var,h.launch_var,vt,vu,vx]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> norm_num

assert_kernel_only Forecast.pythagoras
assert_kernel_only Forecast.optimal
assert_kernel_only Forecast.unique
assert_kernel_only Forecast.same_mean
assert_kernel_only Forecast.variance_split
assert_kernel_only TurnMoments.varQ
assert_kernel_only TurnMoments.varI
assert_kernel_only TurnMoments.cov
assert_kernel_only TurnMoments.cert_var
assert_kernel_only TurnMoments.early_var
assert_kernel_only TurnMoments.launch_var
assert_kernel_only TurnMoments.cert_mean
assert_kernel_only TurnMoments.early_mean
assert_kernel_only TurnMoments.launch_mean
assert_kernel_only Forecast.gain_eq
assert_kernel_only fractions


/- An observed final slope selects a target and its conditional forecast.
This result uses both first-moment identities on the same observation field. -/
omit [IsProbabilityMeasure μ] in
theorem select {U : Ω → ℝ} {A : Set Ω} (ha : MeasurableSet[G] A)
    (ht : Forecast μ G T (cert C Q)) (hu : Forecast μ G U (early Q)) :
    Forecast μ G (A.indicator T + Aᶜ.indicator U)
      (launch C Q (A.indicator (fun _ => 1))) := by
  have hm : MeasurableSet A := ht.subfield A ha
  have he : launch C Q (A.indicator (fun _ => 1)) =
      A.indicator (cert C Q) + Aᶜ.indicator (early Q) := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [launch,cert,early,hω]
  rw [he]
  refine ⟨ht.subfield,(ht.target.indicator hm.nullMeasurableSet).add (hu.target.indicator hm.compl.nullMeasurableSet),
    (ht.pred.indicator hm.nullMeasurableSet).add (hu.pred.indicator hm.compl.nullMeasurableSet),
    (ht.seen.indicator ha).add (hu.seen.indicator ha.compl),?_⟩
  intro H hs hH
  have hi : Integrable (fun ω => (T ω - cert C Q ω) * A.indicator H ω) μ :=
    (ht.target.sub ht.pred).integrable_mul (hH.indicator hm.nullMeasurableSet)
  have hj : Integrable (fun ω => (U ω - early Q ω) * Aᶜ.indicator H ω) μ :=
    (hu.target.sub hu.pred).integrable_mul (hH.indicator hm.compl.nullMeasurableSet)
  have hzero := ht.tested _ (hs.indicator ha) (hH.indicator hm.nullMeasurableSet)
  have hzero' := hu.tested _ (hs.indicator ha.compl) (hH.indicator hm.compl.nullMeasurableSet)
  calc
    _ = ∫ ω, (T ω - cert C Q ω) * A.indicator H ω +
        (U ω - early Q ω) * Aᶜ.indicator H ω ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          by_cases hω : ω ∈ A <;> simp [hω]
    _ = 0 := by rw [integral_add hi hj,hzero,hzero',add_zero]

assert_kernel_only select
end TetraStereo.Engine.RingSaddle.Predict
end
