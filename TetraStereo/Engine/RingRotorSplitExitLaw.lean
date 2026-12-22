module

public import TetraStereo.Engine.RingRotorSplitExitInfo

@[expose] public section

/-!
# A uniform probability bound for the random precision exponent

All record lengths beyond a chosen prefix are covered, including infinity.
No distributional approximation or exit estimate is assumed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {L h K v a : ℝ} {n : ℕ} {N : Option ℕ}

def clip (x : ℝ) := min 1 (max 0 x)

def cdf (μ : Measure Ω) (X : ℕ → Ω → ℝ) (a L : ℝ) (N : Option ℕ) (x : ℝ) :=
  μ.real {ω | exponent a L (fun i => X i ω) N ≤ x}

theorem clip_mem (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

/-- The contribution of a prefix that has not yet exited. -/
def residual (K v L : ℝ) (n : ℕ) := (L+K)^2 / (n*v)

theorem Clock.late_le (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (hn : 0 < n) :
    (∫ ω, live L h (stopped X L h n ω) ∂μ) ≤ residual K v L n := by
  have hv := H.nondegenerate
  exact (le_div_iff₀' (by positivity : 0 < (n:ℝ)*v)).mpr (H.late hh n)

theorem Clock.affine (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L)
    (n : ℕ) {E : Set Ω} (he : MeasurableSet E) :
    Integrable (fun ω => L * E.indicator (1 : Ω → ℝ) ω + stopped X L h n ω) μ ∧
    (∫ ω, L * E.indicator (1 : Ω → ℝ) ω + stopped X L h n ω ∂μ) = L * μ.real E := by
  have hi : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator he
  have hs := (bounded_integrable (stopped_measurable H.measurable L h n) (H.norm_bound hh n)).1
  refine ⟨(hi.const_mul L).add hs,?_⟩
  rw [integral_add (hi.const_mul L) hs, integral_const_mul, integral_indicator_one he,
    H.stopped_mean hh n, add_zero]

theorem Clock.upper_event (H : Clock μ X K v) (hL : 0 < L) (hh : h ∈ Icc (0:ℝ) L)
    (hn : 0 < n) {E : Set Ω} (he : MeasurableSet E)
    (hit : ∀ᵐ ω ∂μ, h ≤ stopped X L h n ω → ω ∉ E) :
    L * μ.real E ≤ h+K + L * residual K v L n := by
  obtain ⟨hi,heq⟩ := H.affine hh n he
  have hl := live_int (μ := μ) L h (stopped_measurable H.measurable L h n)
  have hu : Integrable (fun ω => h+K + L * live L h (stopped X L h n ω)) μ :=
    (integrable_const _).add (hl.const_mul _)
  have hf := integral_mono_ae hi hu (by
    filter_upwards [H.ae_bound,hit] with ω hw ht
    have hb : stopped X L h n ω ∈ Icc (h-L-K) (h+K) := frozen_bound hh H.nonneg hw n
    have hk := H.nonneg
    by_cases hw' : ω ∈ E
    · rw [indicator_of_mem hw', Pi.one_apply, mul_one]
      have ht' : stopped X L h n ω < h := lt_of_not_ge (fun hp => ht hp hw')
      rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩ | ⟨h₀,e⟩
      · rw [e]; linarith
      · have : stopped X L h n ω < h-L := lt_of_not_ge (fun h₁ => h₀ ⟨h₁,ht'⟩)
        rw [e]; linarith
    · rw [indicator_of_notMem hw']
      rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩ | ⟨_,e⟩ <;>
        rw [e] <;> linarith [hb.2])
  rw [heq, integral_add (integrable_const _) (hl.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hf
  exact hf.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.late_le hh hn) hL.le))

theorem Clock.lower_event (H : Clock μ X K v) (hL : 0 < L) (hh : h ∈ Icc (0:ℝ) L)
    (hn : 0 < n) {E : Set Ω} (he : MeasurableSet E)
    (hit : ∀ᵐ ω ∂μ, stopped X L h n ω < h-L → ω ∈ E) :
    h-K - L * residual K v L n ≤ L * μ.real E := by
  obtain ⟨hi,heq⟩ := H.affine hh n he
  have hl := live_int (μ := μ) L h (stopped_measurable H.measurable L h n)
  have hu : Integrable (fun ω => h-K - L * live L h (stopped X L h n ω)) μ :=
    (integrable_const _).sub (hl.const_mul _)
  have hf := integral_mono_ae hu hi (by
    filter_upwards [H.ae_bound,hit] with ω hw ht
    have hb : stopped X L h n ω ∈ Icc (h-L-K) (h+K) := frozen_bound hh H.nonneg hw n
    have hk := H.nonneg
    by_cases hw' : ω ∈ E
    · rw [indicator_of_mem hw', Pi.one_apply, mul_one]
      rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩ | ⟨_,e⟩ <;>
        rw [e] <;> linarith [hb.1]
    · rw [indicator_of_notMem hw']
      have ht' : h-L ≤ stopped X L h n ω := le_of_not_gt (fun hp => hw' (ht hp))
      rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩ | ⟨h₀,e⟩
      · rw [e]; linarith
      · have : h ≤ stopped X L h n ω := le_of_not_gt (fun h₁ => h₀ ⟨ht',h₁⟩)
        rw [e]; linarith)
  rw [heq, integral_sub (integrable_const _) (hl.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hf
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (H.late_le hh hn) hL.le) _).trans hf

/-- Nonasymptotic uniform Kolmogorov bound, also valid for the infinite record. -/
theorem Clock.distribution (H : Clock μ X K v) (ha : 0 ≤ a) (hL : 0 < L)
    (hn : 0 < n) (hb : beyond n N) (x : ℝ) :
    |cdf μ X a L N x - clip x| ≤ (log (charge a K n)+K)/L + residual K v L n := by
  let E := {ω | exponent a L (fun i => X i ω) N ≤ x}
  have he : MeasurableSet E := measurableSet_le
    (exponent_measurable H.measurable a L N) measurable_const
  have hc := charge_gt a K n
  have hc' := zero_lt_one.trans hc
  have hk := H.nonneg
  have hd := log_pos hc
  have hv := H.nondegenerate
  have hr : 0 ≤ residual K v L n := by unfold residual; positivity
  have hp : 0 ≤ L * μ.real E := mul_nonneg hL.le measureReal_nonneg
  have hp' : L * μ.real E ≤ L := mul_le_of_le_one_right hL.le measureReal_le_one
  have hx := clip_mem x
  let z := L * clip x
  have hz : 0 ≤ z := mul_nonneg hL.le hx.1
  have hz' : z ≤ L := mul_le_of_le_one_right hL.le hx.2
  have hu : L * μ.real E ≤ z + log (charge a K n)+K + L * residual K v L n := by
    by_cases hi : z + log (charge a K n) ≤ L
    · have hh : z + log (charge a K n) ∈ Icc (0:ℝ) L := ⟨by linarith,hi⟩
      have hxx : x ≤ clip x := by
        unfold clip
        refine le_min ?_ (le_max_right ..)
        by_contra! hf
        have : clip x = 1 := min_eq_left (hf.le.trans (le_max_right ..))
        unfold z at hi
        rw [this,mul_one] at hi
        linarith
      apply H.upper_event hL hh hn he
      filter_upwards [H.ae_bound] with ω hw ht hw'
      have hi' := upper_info ha hL hw hb ht
      have hj := record_pos ha L (fun i => X i ω) hb
      have hg := log_le_log (exp_pos _) hi'
      rw [log_exp, log_mul hc'.ne' hj.ne'] at hg
      have hh' := (div_le_iff₀ (by positivity : 0 < 2*L)).mp
        (show exponent a L (fun i => X i ω) N ≤ x from hw')
      unfold z at hg
      nlinarith only [hg,hh',hd,mul_le_mul_of_nonneg_left hxx hL.le]
    · nlinarith only [hp', hi, hk, mul_nonneg hL.le hr]
  have hl : z - log (charge a K n)-K - L * residual K v L n ≤ L * μ.real E := by
    by_cases hi : 0 ≤ z - log (charge a K n)
    · have hh : z - log (charge a K n) ∈ Icc (0:ℝ) L := ⟨hi,by linarith⟩
      have hxx : clip x ≤ x := by
        refine (min_le_right _ _).trans (max_le ?_ le_rfl)
        by_contra! hf
        have : clip x = 0 := by simp [clip,max_eq_left hf.le]
        unfold z at hi
        rw [this,mul_zero] at hi
        linarith
      apply H.lower_event hL hh hn he
      filter_upwards [H.ae_bound] with ω hw ht
      have hi' := lower_info ha hL hh.2 hw ht N
      have hj := record_pos ha L (fun i => X i ω) hb
      have hg := log_le_log hj hi'
      rw [log_mul hc'.ne' (exp_pos _).ne', log_exp] at hg
      apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
      unfold z at hg
      nlinarith only [hg,hd,mul_le_mul_of_nonneg_left hxx hL.le]
    · nlinarith only [hp, hi, hk, mul_nonneg hL.le hr]
  change |μ.real E - clip x| ≤ _
  rw [← mul_le_mul_iff_right₀ hL, show L * |μ.real E - clip x| = |L * (μ.real E - clip x)| by rw [abs_mul, abs_of_pos hL]]
  unfold z at hu hl
  rw [mul_add, mul_div_cancel₀ _ hL.ne']
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

assert_kernel_only Clock.distribution

end TetraStereo.Engine.RingSaddle.SplitExit
