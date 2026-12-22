module

public import TetraStereo.Engine.RingRotorSplitPoissonBrownianFair

@[expose] public section

/-!
# Brownian clock prediction from conditional Laplace identities

The only inputs beyond the Brownian process are the two conditional time
transforms, tested against the actual observed sign and range sequence.
The fair selection of squared recording times follows from these transforms
and the proven independence of the terminal sign and the entire sequence.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {C D s : ℝ} {T : Ω → ℝ} [IsProbabilityMeasure μ]

theorem lap_rates_meas (D : ℝ) (hs : 0 < s) :
    Measurable (fun x : Turns.Path => lap (rates D id x) s) := by
  let f (p : ℕ × ℕ) (x : Turns.Path) := Real.log (1+s*rates D id x p)
  have hm (p : ℕ × ℕ) : Measurable (f p) := by
    have hp : Measurable (fun x : Turns.Path => prepend D x p.1) := by
      obtain ⟨(_|n),j⟩ := p
      · exact measurable_const
      · exact measurable_pi_apply n
    exact (measurable_const.add (measurable_const.mul
      ((hp.pow_const 2).mul measurable_const))).log
  have hn (p : ℕ × ℕ) (x : Turns.Path) : 0 ≤ f p x :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hs.le (modes_pos _ _)))
  have he : (fun x : Turns.Path => exponent (rates D id x) s) =
      fun x => (∑' p, ENNReal.ofReal (f p x)).toReal := by
    funext x
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hn _ _)]
    rfl
  change Measurable fun x : Turns.Path => Real.exp (-(fun x => exponent (rates D id x) s) x)
  rw [he]
  exact (Measurable.tsum fun p => (hm p).ennreal_ofReal).ennreal_toReal.neg.exp

namespace Process

theorem lap_half (P : Process μ ℱ B) (hc : 0 < C)
    (h : Transform μ (switchData B C) T (rates D (ranges B C))) (hs : 0 < s) :
    (∫ ω in endingHigh B C, Real.exp (-(s*T ω)) ∂μ) =
      (∫ ω, Real.exp (-(s*T ω)) ∂μ) / 2 := by
  have hi : Integrable (fun ω => lap (rates D (ranges B C) ω) s) μ := by
    refine Integrable.of_bound (h.seen s hs).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    have ht := lap_range (modes_pos (prepend D (ranges B C ω))) hs
    exact (Real.norm_of_nonneg ht.1.le).trans_le ht.2
  have hp : StronglyMeasurable[switchData B C] (bit (endingHigh B C)) :=
    stronglyMeasurable_const.indicator (endingHigh_data B C)
  have hh := h.law s hs _ hp (P.turn_moments hc).i2
  have he (f : Ω → ℝ) : (fun ω => f ω * bit (endingHigh B C) ω) =
      (endingHigh B C).indicator f := by
    funext ω
    by_cases hω : ω ∈ endingHigh B C <;> simp [bit,hω]
  have hm := P.endingHigh_meas C
  rw [he (fun ω => Real.exp (-(s*T ω))),he (fun ω => lap (rates D (ranges B C) ω) s),
    integral_indicator hm,integral_indicator hm] at hh
  have hu : (∫ ω, Real.exp (-(s*T ω)) ∂μ) = ∫ ω, lap (rates D (ranges B C) ω) s ∂μ := by
    simpa using h.law s hs (fun _ => 1) stronglyMeasurable_const (memLp_const _)
  rw [hu,hh]
  exact P.ranges_half hc _ (lap_rates_meas D hs) hi

theorem recording_half (P : Process μ ℱ B) (hc : 0 < C)
    (h : Transform μ (switchData B C) T (rates D (ranges B C))) :
    (∫ ω in endingHigh B C, T ω ^ 2 ∂μ) = (∫ ω, T ω ^ 2 ∂μ) / 2 := by
  have ht := (h.time_L2 ((P.data_restart hc).data D)).integrable_sq
  have hl (ν : Measure Ω) (hle : ν ≤ μ) :
      Tendsto (fun s => ∫ ω, Clock.diff s (T ω)^2 ∂ν) (𝓝[>] 0) (𝓝 (∫ ω, T ω ^ 2 ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => T ω ^ 2)
      (Eventually.of_forall fun _ => (((h.diff_meas _).mono_measure hle).pow_const
        2).aestronglyMeasurable) ?_ (ht.mono_measure hle) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_mono hle h.pos] with ω hw
      have hp : 0 < s := hs
      have he := diff_bounds hp hw
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_trans (by positivity) he.1) he.2 2
    · filter_upwards [ae_mono hle h.pos] with ω hw using (diff_lim hw).pow 2
  refine tendsto_nhds_unique (hl _ Measure.restrict_le_self) ?_
  apply ((hl μ le_rfl).div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun ω => Real.exp (-(t*T ω))) μ :=
    Integrable.of_bound ((aemeasurable_const.mul h.time).neg.exp).aestronglyMeasurable
      1 (h.exp_bound ht)
  have hq := mul_pos two_pos hp
  have he (x : ℝ) : Clock.diff s x ^ 2 =
      (1 - 2*Real.exp (-(s*x)) + Real.exp (-(2*s*x))) / s^2 := by
    rw [diff,div_pow,show -(2*s*x) = -(s*x) + -(s*x) by ring,Real.exp_add]
    ring
  have hv (ν : Measure Ω) [IsFiniteMeasure ν] (hle : ν ≤ μ) :
      (∫ ω, Clock.diff s (T ω)^2 ∂ν) =
        (ν.real univ - 2 * (∫ ω, Real.exp (-(s*T ω)) ∂ν) +
          (∫ ω, Real.exp (-(2*s*T ω)) ∂ν)) / s^2 := by
    have hi' := ((hi s hp).mono_measure hle).const_mul (2:ℝ)
    have hu : Integrable (fun ω => 1 - 2 * Real.exp (-(s*T ω))) ν :=
      (integrable_const (1:ℝ)).sub hi'
    simp only [he,integral_div]
    rw [integral_add hu ((hi _ hq).mono_measure hle),
      integral_sub (integrable_const _) hi',integral_const_mul,integral_const,smul_eq_mul,mul_one]
  have hm : μ.real (endingHigh B C) = 1/2 := P.fair_endpoint hc (Or.inr rfl)
  rw [hv μ le_rfl,hv _ Measure.restrict_le_self,measureReal_restrict_apply_univ,
    probReal_univ,hm,P.lap_half hc h hp,P.lap_half hc h hq]
  ring

end Process

def earlier (B : ℝ → Ω → ℝ) (C : ℝ) (ω : Ω) := Extrema.early (track B ω) C

def maximumTime (B : ℝ → Ω → ℝ) (C : ℝ) (ω : Ω) :=
  Extrema.firstTime (track B ω) (Extrema.high (track B ω) C)

namespace Process

theorem prediction (P : Process μ ℱ B) (hc : 0 < C)
    (ht : Transform μ (switchData B C) (time B C) (rates C (ranges B C)))
    (hu : Transform μ (switchData B C) (earlier B C) (rates 0 (ranges B C))) :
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
  have h := P.data_restart hc
  have ft := h.forecast ht
  have fu : Predict.Forecast μ (switchData B C) (earlier B C)
      (Predict.early (quadratic (ranges B C))) := by
    have he : Predict.cert 0 (quadratic (ranges B C)) = Predict.early (quadratic (ranges B C)) := by
      ext ω
      simp [Predict.cert,Predict.early]
    rw [← he]
    exact h.forecast hu
  have hy := Predict.select (endingHigh_data B C) ft fu
  have he : chooseTime (endingHigh B C) (time B C) (earlier B C) =ᵐ[μ] maximumTime B C :=
    P.maximum_time hc
  have fx : Predict.Forecast μ (switchData B C) (maximumTime B C)
      (Predict.launch C (quadratic (ranges B C)) (bit (endingHigh B C))) := by
    refine ⟨hy.subfield,hy.target.ae_eq he,hy.pred,hy.seen,?_⟩
    intro g hg hi
    refine (integral_congr_ae ?_).trans (hy.tested g hg hi)
    filter_upwards [he] with ω hω
    rw [← hω]
    rfl
  have t₂ : (∫ ω, time B C ω ^ 2 ∂μ) = C^4/3 := by rw [h.time_second ht]; ring
  have u₂ : (∫ ω, earlier B C ω ^ 2 ∂μ) = C^4/15 := by rw [h.time_second hu]; ring
  have x₂ : (∫ ω, maximumTime B C ω ^ 2 ∂μ) = C^4/5 := by
    have hm := P.endingHigh_meas C
    have hj := integral_add_compl hm fu.target.integrable_sq
    have hk := P.recording_half hc hu
    let A := endingHigh B C
    let F := fun ω => time B C ω ^ 2
    let G := fun ω => earlier B C ω ^ 2
    have hv : (fun ω => maximumTime B C ω ^ 2) =ᵐ[μ]
        fun ω => A.indicator F ω + Aᶜ.indicator G ω := by
      filter_upwards [he] with ω hω
      rw [← hω]
      by_cases ha : ω ∈ endingHigh B C <;> simp [A,F,G,chooseTime,ha]
    rw [integral_congr_ae hv,integral_add (ft.target.integrable_sq.indicator hm)
      (fu.target.integrable_sq.indicator hm.compl),integral_indicator hm,
      integral_indicator hm.compl,P.recording_half hc ht]
    linarith
  exact ⟨ft,fu,fx,t₂,u₂,x₂,
    Predict.fractions (P.turn_moments hc) ft fu fx t₂ u₂ x₂⟩

end Process
assert_kernel_only lap_rates_meas
assert_kernel_only Process.lap_half
assert_kernel_only Process.recording_half
assert_kernel_only Process.prediction
end TetraStereo.Engine.RingSaddle.Wiener
end
