module

public import TetraStereo.Engine.RingRotorSplitExitAverage
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section

/-!
# Geometric scales on one schedule

The stopped partial sums, divided by their own scales, have vanishing empirical
mean. The cubic truncation eventually contains every fixed fractional exit.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K v c r : ℝ}

def scale (c : ℝ) (i : ℕ) := c^(i+1)
def ticks (c : ℝ) (i : ℕ) := ⌈(scale c i)^3⌉₊
def sample (X : ℕ → Ω → ℝ) (c r : ℝ) (i : ℕ) (ω : Ω) :=
  stopped X (scale c i) (r * scale c i) (ticks c i) ω / scale c i

theorem scale_ge (hc : 1 < c) (i : ℕ) : 1 ≤ scale c i := one_le_pow₀ hc.le
theorem scale_pos (hc : 1 < c) (i : ℕ) : 0 < scale c i :=
  zero_lt_one.trans_le (scale_ge hc i)

theorem scale_top (hc : 1 < c) : Tendsto (scale c) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hc).comp (tendsto_add_atTop_nat 1)

theorem frac_mem (hc : 1 < c) (hr : r ∈ Icc (0:ℝ) 1) (i : ℕ) :
    r*scale c i ∈ Icc (0:ℝ) (scale c i) :=
  ⟨mul_nonneg hr.1 (scale_pos hc i).le,mul_le_of_le_one_left (scale_pos hc i).le hr.2⟩

theorem ticks_mono (hc : 1 < c) : Monotone (ticks c) := by
  intro i j hij
  exact Nat.ceil_mono (pow_le_pow_left₀ (scale_pos hc i).le
    (pow_le_pow_right₀ hc.le (Nat.succ_le_succ hij)) _)

theorem Clock.sample_mean (H : Clock μ X K v) (hc : 1 < c) (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, sample X c r i ω) / (n:ℝ))
      atTop (𝓝 0) := by
  have hh := frac_mem hc hr
  have hk := H.nonneg
  apply average_ae (Z := sample X c r) (b := 1+K) hc (sq_nonneg (1+K))
  · intro i j
    unfold sample
    simp only [div_mul_div_comm]
    exact (H.cross_int (hh i) (hh j) _ _).div_const _
  · intro i j hij
    unfold sample
    simp only [div_mul_div_comm, integral_div]
    have h₁ := scale_pos hc i
    have h₂ := scale_pos hc j
    have hp := zero_lt_one.trans hc
    have hm := H.cross (hh i) (hh j) (ticks_mono hc hij)
    refine (div_le_div_of_nonneg_right hm (mul_pos h₁ h₂).le).trans ?_
    have hsq : (scale c i + K)^2 ≤ (scale c i * (1+K))^2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [scale_ge hc i]) _
    refine (div_le_div_of_nonneg_right hsq (mul_pos h₁ h₂).le).trans ?_
    apply le_of_eq
    unfold scale
    rw [pow_succ,pow_succ]
    field_simp
    ring
  · filter_upwards [ae_all_iff.mpr (fun i => H.norm_bound (hh i) (ticks c i))] with ω ho
    intro i
    unfold sample
    apply (le_div_iff₀ (scale_pos hc i)).mpr
    nlinarith only [(abs_le.mp (ho i)).1,
      mul_le_mul_of_nonneg_right (scale_ge hc i) hk]

theorem Clock.early (H : Clock μ X K v) (hc : 1 < c) (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, stopped X (scale c i) (r * scale c i) (ticks c i) ω ∉
      Ico (r * scale c i - scale c i) (r * scale c i) := by
  let f := fun i ω => live (scale c i) (r * scale c i)
    (stopped X (scale c i) (r * scale c i) (ticks c i) ω)
  have hi (i : ℕ) : Integrable (f i) μ :=
    live_int _ _ (stopped_measurable H.measurable _ _ _)
  have hp := zero_lt_one.trans hc
  have hg := summable_geometric_of_lt_one (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hc)
  have hs : Summable fun i => ∫ ω, ‖f i ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun ω => norm_nonneg (f i ω)))
      ?_ (((summable_nat_add_iff 1).mpr hg).mul_left ((1+K)^2/v))
    intro i
    have e (ω : Ω) : ‖f i ω‖ = f i ω := by
      unfold f
      rcases live_cases (scale c i) (r * scale c i)
        (stopped X (scale c i) (r * scale c i) (ticks c i) ω) with ⟨_,he⟩ | ⟨_,he⟩ <;> simp [he]
    simp_rw [e]
    have hn : 0 < ticks c i := Nat.ceil_pos.mpr (pow_pos (scale_pos hc i) _)
    refine (H.late_le (frac_mem hc hr i) hn).trans ?_
    rw [inv_pow, ← div_eq_mul_inv]
    exact residual_cubic H.nonneg H.nondegenerate (scale_ge hc i)
  filter_upwards [ae_vanish hi hs] with ω hw
  filter_upwards [hw.eventually (gt_mem_nhds zero_lt_one)] with i he
  intro ht
  change live _ _ _ < 1 at he
  simp [live, ht] at he

def average (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, f i)/(n:ℝ)

theorem cesaro {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (average f) atTop (𝓝 x) := by
  exact h.cesaro.congr' (Eventually.of_forall fun n => (div_eq_inv_mul _ _).symm)

theorem avg_sub (u v : ℕ → ℝ) (n : ℕ) :
    average (fun i => u i-v i) n = average u n - average v n := by
  rw [average,average,average,Finset.sum_sub_distrib, sub_div]

theorem avg_le {u v : ℕ → ℝ} (h : ∀ i, u i ≤ v i) (n : ℕ) :
    average u n ≤ average v n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem Clock.observation (H : Clock μ X K v) (hc : 1 < c) (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂μ, Tendsto (average fun i => r - sample X c r i ω) atTop (𝓝 r) := by
  filter_upwards [H.sample_mean hc hr] with ω hw
  have he := (cesaro (tendsto_const_nhds (x := r) (f := atTop (α := ℕ)))).sub hw
  rw [sub_zero] at he
  exact he.congr' (Eventually.of_forall fun n => (avg_sub (fun _ => r)
    (fun i => sample X c r i ω) n).symm)

assert_kernel_only Clock.observation
assert_kernel_only Clock.early
end TetraStereo.Engine.RingSaddle.SplitExit
