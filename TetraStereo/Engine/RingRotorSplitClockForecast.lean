module

public import TetraStereo.Engine.RingRotorSplitClockKernel
public import TetraStereo.Engine.RingRotorSplitPredict
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Inverting conditional transforms at zero

A Laplace identity against observed test functions gives the least-squares
forecast and the unconditional second moment. No integrability of the time
is assumed. Fatou first supplies square integrability from the transformed
second differences. Dominated convergence then gives equality.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace TetraStereo.Engine.RingSaddle.Clock

variable {ι Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} {a : Ω → ι → ℝ} {T P V H : Ω → ℝ}

/-- The conditional Laplace transform in exponential-mode coordinates. -/
structure Transform (μ : Measure Ω) (G : MeasurableSpace Ω) (T : Ω → ℝ)
    (a : Ω → ι → ℝ) : Prop where
  sub : G ≤ m
  time : AEMeasurable T μ
  pos : ∀ᵐ ω ∂μ, 0 ≤ T ω
  seen : ∀ s : ℝ, 0 < s → AEMeasurable (fun ω => lap (a ω) s) μ
  law : ∀ s : ℝ, 0 < s → ∀ H : Ω → ℝ, StronglyMeasurable[G] H → MemLp H 2 μ →
    (∫ ω, Real.exp (-(s*T ω)) * H ω ∂μ) = ∫ ω, lap (a ω) s * H ω ∂μ

/-- Summability concerns the observed modes, not the latent clock. -/
structure Modes (μ : Measure Ω) (a : Ω → ι → ℝ) (P V : Ω → ℝ) : Prop where
  pos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ a ω i
  mass : ∀ᵐ ω ∂μ, HasSum (a ω) (P ω)
  sq : ∀ᵐ ω ∂μ, HasSum (fun i => a ω i ^ 2) (V ω)
  pred : MemLp P 2 μ
  spread : Integrable V μ

theorem integrable_limit {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {b : ℝ}
    (hm : AEMeasurable f μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ f ω)
    (hi : ∀ n, Integrable (F n) μ) (hp : ∀ n ω, 0 ≤ F n ω)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (he : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 b)) :
    Integrable f μ := by
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have hl := lintegral_liminf_le' (u := atTop) (fun n => (hi n).aemeasurable.ennreal_ofReal)
  have hu : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ) atTop
      (𝓝 (ENNReal.ofReal b)) := by
    apply (ENNReal.tendsto_ofReal he).congr'
    exact Eventually.of_forall fun n => ofReal_integral_eq_lintegral_ofReal
      (hi n) (Eventually.of_forall (hp n))
  rw [hu.liminf_eq] at hl
  refine lt_of_le_of_lt (le_trans (le_of_eq (lintegral_congr_ae ?_)) hl) ENNReal.ofReal_lt_top
  filter_upwards [ht] with ω h using (ENNReal.tendsto_ofReal h).liminf_eq.symm

namespace Transform

variable (h : Transform μ G T a) (d : Modes μ a P V)

include h in
theorem diff_meas (s : ℝ) : AEMeasurable (fun ω => diff s (T ω)) μ :=
  (aemeasurable_const.sub ((aemeasurable_const.mul h.time).neg.exp)).div_const s

include h in
theorem exp_bound {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂μ, ‖Real.exp (-(s*T ω))‖ ≤ (1:ℝ) := by
  filter_upwards [h.pos] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hω))

variable [IsProbabilityMeasure μ]

include h d in
theorem slope_test {s : ℝ} (hs : 0 < s) (hh : StronglyMeasurable[G] H)
    (hi : MemLp H 2 μ) :
    (∫ ω, diff s (T ω) * H ω ∂μ) = ∫ ω, slope (a ω) s * H ω ∂μ := by
  have hm : Integrable H μ := hi.integrable (by norm_num)
  have hx : Integrable (fun ω => Real.exp (-(s*T ω)) * H ω) μ := by
    refine hm.norm.mono' (((aemeasurable_const.mul h.time).neg.exp).mul
      hi.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [h.exp_bound hs] with ω hω
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hω
  have hy : Integrable (fun ω => lap (a ω) s * H ω) μ := by
    refine hm.norm.mono' ((h.seen s hs).mul hi.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [d.pos] with ω hω
    have hl := lap_range hω hs
    rw [norm_mul,Real.norm_of_nonneg hl.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hl.2
  simp only [diff,slope,div_mul_eq_mul_div,sub_mul,one_mul]
  rw [integral_div,integral_div,integral_sub hm hx, integral_sub hm hy,h.law s hs H hh hi]

include h d in
theorem square_test {s : ℝ} (hs : 0 < s) :
    (∫ ω, diff s (T ω)^2 ∂μ) = ∫ ω, square (a ω) s ∂μ := by
  have hx (t : ℝ) (ht : 0 < t) : Integrable (fun ω => Real.exp (-(t*T ω))) μ :=
    Integrable.of_bound ((aemeasurable_const.mul h.time).neg.exp).aestronglyMeasurable
      1 (h.exp_bound ht)
  have hy (t : ℝ) (ht : 0 < t) : Integrable (fun ω => lap (a ω) t) μ := by
    refine Integrable.of_bound (h.seen t ht).aestronglyMeasurable 1 ?_
    filter_upwards [d.pos] with ω hω
    have hl := lap_range hω ht
    rw [Real.norm_of_nonneg hl.1.le]
    exact hl.2
  have he (x : ℝ) : diff s x ^ 2 =
      (1 - 2*Real.exp (-(s*x)) + Real.exp (-(2*s*x))) / s^2 := by
    rw [diff,div_pow,show -(2*s*x) = -(s*x) + -(s*x) by ring,Real.exp_add]
    ring
  have hw (t : ℝ) (ht : 0 < t) :
      (∫ ω, Real.exp (-(t*T ω)) ∂μ) = ∫ ω, lap (a ω) t ∂μ := by
    simpa using h.law t ht (fun _ => 1) stronglyMeasurable_const (memLp_const _)
  have hp := mul_pos two_pos hs
  simp only [he,square,integral_div]
  have hi : Integrable (fun ω => 1 - 2*Real.exp (-(s*T ω))) μ :=
    (integrable_const _).sub ((hx s hs).const_mul _)
  have hj : Integrable (fun ω => 1 - 2*lap (a ω) s) μ :=
    (integrable_const _).sub ((hy s hs).const_mul _)
  rw [integral_add hi (hx _ hp),integral_add hj (hy _ hp),
    integral_sub (integrable_const _) ((hx s hs).const_mul _),
    integral_sub (integrable_const _) ((hy s hs).const_mul _),
    integral_const_mul,integral_const_mul,hw s hs,hw _ hp]

include h d in
theorem second_limit :
    Tendsto (fun s => ∫ ω, diff s (T ω)^2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, (P ω)^2 + V ω ∂μ)) := by
  have ht : Tendsto (fun s => ∫ ω, square (a ω) s ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, (P ω)^2 + V ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => (P ω)^2 + V ω)
      ?_ ?_ (d.pred.integrable_sq.add d.spread) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((aemeasurable_const.sub (aemeasurable_const.mul (h.seen s hs)) |>.add
        (h.seen _ (mul_pos two_pos hs))).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [d.pos,d.mass,d.sq] with ω hp hm hv
      have he := square_bounds hp hm.summable hv.summable hs
      rw [Real.norm_of_nonneg he.1,← hm.tsum_eq,← hv.tsum_eq]
      exact he.2
    · filter_upwards [d.pos,d.mass,d.sq] with ω hp hm hv
      rw [← hm.tsum_eq,← hv.tsum_eq]
      exact square_lim hp hm.summable hv.summable
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (h.square_test d hs).symm

include h d in
theorem time_L2 : MemLp T 2 μ := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hp⟩
  have hi (n : ℕ) : Integrable (fun ω => diff (r n) (T ω)^2) μ := by
    refine Integrable.of_bound ((h.diff_meas _).pow_const 2).aestronglyMeasurable
      ((1/r n)^2) ?_
    filter_upwards [h.pos] with ω ht
    have he := (diff_bounds (hp n) ht).1
    have hn : 0 ≤ diff (r n) (T ω) := le_trans (by have := hp n; positivity) he
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hn (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.exp_pos _).le) (hp n).le) 2
  apply (memLp_two_iff_integrable_sq h.time.aestronglyMeasurable).mpr
  refine integrable_limit (h.time.pow_const 2) (Eventually.of_forall fun _ => sq_nonneg _)
    hi (fun _ _ => sq_nonneg _) ?_ ((h.second_limit d).comp hr)
  filter_upwards [h.pos] with ω ht using ((diff_lim ht).comp hr).pow 2

include h d in
theorem second :
    (∫ ω, T ω^2 ∂μ) = (∫ ω, P ω^2 ∂μ) + (∫ ω, V ω ∂μ) := by
  rw [← integral_add d.pred.integrable_sq d.spread]
  refine tendsto_nhds_unique ?_ (h.second_limit d)
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => T ω ^ 2)
    (Eventually.of_forall fun _ => ((h.diff_meas _).pow_const 2).aestronglyMeasurable)
    ?_ (h.time_L2 d).integrable_sq ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [h.pos] with ω ht
    have hp : 0 < s := hs
    have he := diff_bounds hp ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_trans (by positivity) he.1) he.2 2
  · filter_upwards [h.pos] with ω ht using (diff_lim ht).pow 2

omit [IsProbabilityMeasure μ] in
private theorem pass_test {f : ℝ → Ω → ℝ} {p : Ω → ℝ}
    (hp : MemLp p 2 μ) (hh : MemLp H 2 μ)
    (hm : ∀ s, 0 < s → AEMeasurable (f s) μ)
    (hb : ∀ s, 0 < s → ∀ᵐ ω ∂μ, 0 ≤ f s ω ∧ f s ω ≤ p ω)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun s => f s ω) (𝓝[>] 0) (𝓝 (p ω))) :
    Tendsto (fun s => ∫ ω, f s ω * H ω ∂μ) (𝓝[>] 0) (𝓝 (∫ ω, p ω * H ω ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖p ω * H ω‖)
    ?_ ?_ (hp.integrable_mul hh).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using
      ((hm s hs).mul hh.aemeasurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hb s hs] with ω hw
    rw [norm_mul,norm_mul,Real.norm_of_nonneg hw.1,
      Real.norm_of_nonneg (hw.1.trans hw.2)]
    exact mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)
  · filter_upwards [ht] with ω hw using hw.mul_const (H ω)

include h d in
theorem forecast (hm : StronglyMeasurable[G] P) : Predict.Forecast μ G T P := by
  refine ⟨h.sub,h.time_L2 d,d.pred,hm,?_⟩
  intro H hs hi
  have ht := h.time_L2 d
  have hl := pass_test (f := fun s ω => diff s (T ω)) ht hi (fun s _ => h.diff_meas s)
    (fun s hp => h.pos.mono fun ω hw => by
      have he := diff_bounds hp hw
      exact ⟨le_trans (by positivity) he.1,he.2⟩)
    (h.pos.mono fun _ hw => diff_lim hw)
  have hr : Tendsto (fun s => ∫ ω, slope (a ω) s * H ω ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, P ω * H ω ∂μ)) := by
    refine pass_test d.pred hi (fun s hp => (aemeasurable_const.sub (h.seen s hp)).div_const s)
      ?_ ?_
    · intro s hpos
      filter_upwards [d.pos,d.mass] with ω hp hsum
      rw [← hsum.tsum_eq]
      exact slope_bounds hp hsum.summable hpos
    · filter_upwards [d.pos,d.mass] with ω hp hsum
      rw [← hsum.tsum_eq]
      exact slope_lim hp hsum.summable
  have he := tendsto_nhds_unique (hl.congr' (show
      (fun s => ∫ ω, diff s (T ω)*H ω ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s => ∫ ω, slope (a ω) s*H ω ∂μ) from by
        filter_upwards [self_mem_nhdsWithin] with s hp using h.slope_test d hp hs hi)) hr
  have hx : Integrable (fun ω => T ω * H ω) μ := ht.integrable_mul hi
  have hy : Integrable (fun ω => P ω * H ω) μ := d.pred.integrable_mul hi
  simp only [sub_mul]
  rw [integral_sub hx hy, he,sub_self]

end Transform

assert_kernel_only Transform.time_L2
assert_kernel_only Transform.forecast
assert_kernel_only Transform.second
end TetraStereo.Engine.RingSaddle.Clock
end
