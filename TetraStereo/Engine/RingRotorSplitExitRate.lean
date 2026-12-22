module

public import TetraStereo.Engine.RingRotorSplitExitLaw

@[expose] public section

/-!
# The cubic horizon gives the uniform logarithmic rate

The bound holds for every real threshold at once. The same constant covers
all finite records of length at least ceil(L³)+1 and the infinite record.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {L K v a : ℝ} {N : Option ℕ}

theorem charge_log (a K : ℝ) (hL : 1 ≤ L) :
    log (charge a K ⌈L^3⌉₊) ≤ 3*log L + log (3*envelope a K+1) := by
  have h₁ : 1 ≤ L^3 := one_le_pow₀ hL
  have hn := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
  have hc := envelope_one a K
  have hp := zero_lt_one.trans_le hL
  have hq : 0 < 3*envelope a K+1 := by linarith
  have hch : charge a K ⌈L^3⌉₊ ≤ L^3 * (3*envelope a K+1) := by
    unfold charge
    nlinarith only [h₁, mul_le_mul_of_nonneg_right
      (show (⌈L^3⌉₊:ℝ)+1 ≤ 3*L^3 by linarith) (zero_le_one.trans hc)]
  have he := log_le_log (zero_lt_one.trans (charge_gt _ _ _)) hch
  rw [log_mul (by positivity) hq.ne', log_pow] at he
  norm_num at he
  exact he

theorem residual_cubic (hK : 0 ≤ K) (hv : 0 < v) (hL : 1 ≤ L) :
    residual K v L ⌈L^3⌉₊ ≤ ((1+K)^2/v)/L := by
  have hp := zero_lt_one.trans_le hL
  have hn : L^3 ≤ (⌈L^3⌉₊:ℝ) := Nat.le_ceil _
  have hn' := (show 0 < L^3 by positivity).trans_le hn
  have hs : (L+K)^2 ≤ (L*(1+K))^2 := by
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  unfold residual
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hs hp.le,
    mul_le_mul_of_nonneg_right hn (sq_nonneg (1+K))]

def constant (a K v : ℝ) := 3 + log (3*envelope a K+1) + K + (1+K)^2/v

/-- Explicit Kolmogorov rate with no hidden dependence on threshold or length. -/
theorem Clock.uniform_rate (H : Clock μ X K v) (ha : 0 ≤ a) (hL : exp 1 ≤ L)
    (hb : beyond ⌈L^3⌉₊ N) (x : ℝ) :
    |cdf μ X a L N x - clip x| ≤ constant a K v * (log L / L) := by
  have hl := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hl' := zero_lt_one.trans_le hl
  have he : 1 ≤ log L := by simpa using log_le_log (exp_pos 1) hL
  have hn : 0 < ⌈L^3⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hc := envelope_one a K
  have hd := log_nonneg (show 1 ≤ 3*envelope a K+1 by linarith)
  have hv := H.nondegenerate
  have hk := H.nonneg
  refine (H.distribution ha hl' hn hb x).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (add_le_add (charge_log a K hl) le_rfl) hl'.le) (residual_cubic hk hv hl)).trans ?_
  rw [← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hl']
  unfold constant
  nlinarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ log (3*envelope a K+1) + K + (1+K)^2/v by positivity)]

/-- Any deterministic choice of admissible length has the uniform limiting cdf. -/
theorem Clock.uniform_limit (H : Clock μ X K v) (ha : 0 ≤ a) {N : ℝ → Option ℕ}
    (hb : ∀ᶠ L in atTop, beyond ⌈L^3⌉₊ (N L)) (x : ℝ) :
    Tendsto (fun L => cdf μ X a L (N L) x) atTop (𝓝 (clip x)) := by
  have hlog : Tendsto (fun L => log L / L) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh := hlog.const_mul (constant a K v)
  rw [mul_zero] at hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hh
  filter_upwards [hb,eventually_ge_atTop (exp 1)] with L hi hj
  rw [Real.dist_eq]
  exact H.uniform_rate ha hj hi x

assert_kernel_only Clock.uniform_rate
assert_kernel_only Clock.uniform_limit

end TetraStereo.Engine.RingSaddle.SplitExit
