module

public import TetraStereo.Engine.RingRotorSplitExitMeet

@[expose] public section

/-!
# Replacing an observed exponent threshold by a stopped sum in L¹

The bound is uniform in the threshold on the closed unit interval and in
the length of the continuation past the chosen common prefix.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.SplitExit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K v a L x : ℝ} {n : ℕ} {N : Option ℕ}

def below (u x : ℝ) : ℝ := if u ≤ x then 1 else 0

theorem below_mem (u x : ℝ) : below u x ∈ Icc (0:ℝ) 1 := by
  unfold below
  split <;> simp

theorem below_mono (u : ℝ) : Monotone (below u) := by
  intro x y hxy
  unfold below
  split <;> split <;> linarith

def report (X : ℕ → Ω → ℝ) (a L : ℝ) (N : Option ℕ) (x : ℝ) (ω : Ω) :=
  below (exponent a L (fun i => X i ω) N) x

def approxCDF (X : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :=
  x - stopped X L (x*L) n ω/L

def width (a K L : ℝ) (n : ℕ) := log (charge a K n) / L

theorem level_mem (hL : 0 < L) (hx : x ∈ Icc (0:ℝ) 1) : x*L ∈ Icc (0:ℝ) L :=
  ⟨mul_nonneg hx.1 hL.le,mul_le_of_le_one_left hL.le hx.2⟩

theorem Clock.report_int (H : Clock μ X K v) (a L x : ℝ) (N : Option ℕ) :
    Integrable (report X a L N x) μ ∧
    (∫ ω, report X a L N x ω ∂μ) = cdf μ X a L N x := by
  let E := {ω | exponent a L (fun i => X i ω) N ≤ x}
  have he : MeasurableSet E :=
    measurableSet_le (exponent_measurable H.measurable a L N) measurable_const
  have hw : report X a L N x = E.indicator (1 : Ω → ℝ) := by
    funext ω
    simp [report,below,E,indicator]
  rw [hw]
  exact ⟨(integrable_const (1:ℝ)).indicator he,integral_indicator_one he⟩

theorem Clock.approx_int (H : Clock μ X K v) (hL : 0 < L)
    (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) : Integrable (approxCDF X L n x) μ :=
  (integrable_const _).sub ((bounded_integrable (stopped_measurable H.measurable L _ n)
    (H.norm_bound (level_mem hL hx) n)).1.div_const _)

theorem error_point {u s d : ℝ} (hL : 0 < L) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (hb : s ∈ Icc (x*L-L-K) (x*L+K))
    (hu : x*L ≤ s → x-d < u) (hl : s < x*L-L → u ≤ x+d) :
    |below u x - (x-s/L)| ≤
      K/L + live L (x*L) s + (below u (x+d) - below u (x-d)) := by
  have hm := below_mono u (show x-d ≤ x by linarith)
  have hp := below_mono u (show x ≤ x+d by linarith)
  have h₁ : below u (x-d) - (x-s/L) ≤ K/L + live L (x*L) s := by
    by_cases hs : x*L ≤ s
    · have he : live L (x*L) s = 0 := by simp [live,not_lt.mpr hs]
      rw [below,ite_eq_right (not_le.mpr (hu hs)),he]
      field_simp
      linarith [hb.2]
    have hm' := (below_mem u (x-d)).2
    rcases live_cases L (x*L) s with ⟨_,e⟩ | ⟨hy,e⟩
    · rw [e]
      field_simp
      nlinarith
    · have : s < x*L-L := lt_of_not_ge (fun h => hy ⟨h,lt_of_not_ge hs⟩)
      rw [e]
      field_simp
      nlinarith
  have h₂ : (x-s/L) - below u (x+d) ≤ K/L + live L (x*L) s := by
    by_cases hs : s < x*L-L
    · have he : live L (x*L) s = 0 := by simp [live,not_le.mpr hs]
      rw [below,ite_eq_left (hl hs),he]
      field_simp
      linarith [hb.1]
    have hp' := (below_mem u (x+d)).1
    rcases live_cases L (x*L) s with ⟨_,e⟩ | ⟨hy,e⟩
    · rw [e]
      field_simp
      nlinarith
    · have : x*L ≤ s := le_of_not_gt (fun h => hy ⟨le_of_not_gt hs,h⟩)
      rw [e]
      field_simp
      nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [IsProbabilityMeasure μ] in
theorem Clock.error_ae (H : Clock μ X K v) (ha : 0 ≤ a) (hL : 0 < L)
    (hx : x ∈ Icc (0:ℝ) 1) (hb : beyond n N) :
    let d := width a K L n
    ∀ᵐ ω ∂μ, |report X a L N x ω - approxCDF X L n x ω| ≤
      K/L + live L (x*L) (stopped X L (x*L) n ω) +
        (report X a L N (x+d) ω - report X a L N (x-d) ω) := by
  have hh := level_mem hL hx
  have hc := charge_gt a K n
  have hd := log_pos hc
  filter_upwards [H.ae_bound] with ω hw
  have hj := record_pos ha L (fun i => X i ω) hb
  have h₁ := zero_lt_one.trans hc
  apply error_point hL H.nonneg (div_nonneg hd.le hL.le)
    (frozen_bound hh H.nonneg hw n)
  · intro ht
    have hg := log_le_log (exp_pos _) (upper_info ha hL hw hb ht)
    rw [log_exp, log_mul h₁.ne' hj.ne'] at hg
    rw [exponent,lt_div_iff₀ (by positivity : 0 < 2*L)]
    field_simp
    linarith
  · intro ht
    have hg := log_le_log hj (lower_info ha hL hh.2 hw ht N)
    rw [log_mul h₁.ne' (exp_pos _).ne',log_exp] at hg
    rw [exponent,div_le_iff₀ (by positivity : 0 < 2*L)]
    field_simp
    linarith

def budget (a K v L : ℝ) (n : ℕ) := (log (charge a K n)+K)/L + residual K v L n

theorem Clock.approx_error (H : Clock μ X K v) (ha : 0 ≤ a) (hL : 0 < L)
    (hx : x ∈ Icc (0:ℝ) 1) (hn : 0 < n) (hb : beyond n N) :
    (∫ ω, |report X a L N x ω - approxCDF X L n x ω| ∂μ) ≤ 5 * budget a K v L n := by
  let d := width a K L n
  have hd : 0 ≤ d := div_nonneg (log_nonneg (charge_gt _ _ _).le) hL.le
  have hl := live_int (μ := μ) L (x*L) (stopped_measurable H.measurable L (x*L) n)
  have hs : Integrable (fun ω => K/L + live L (x*L) (stopped X L (x*L) n ω)) μ :=
    (integrable_const _).add hl
  have h₁ := H.report_int a L (x+d) N
  have h₂ := H.report_int a L (x-d) N
  have ht : Integrable (fun ω => report X a L N (x+d) ω - report X a L N (x-d) ω) μ :=
    h₁.1.sub h₂.1
  have hi : Integrable (fun ω => |report X a L N x ω - approxCDF X L n x ω|) μ :=
    ((H.report_int a L x N).1.sub (H.approx_int hL hx n)).abs
  have hr := integral_mono_ae hi (hs.add ht) (H.error_ae ha hL hx hb)
  simp only [Pi.add_apply] at hr
  rw [integral_add hs ht,integral_sub h₁.1 h₂.1,h₁.2,h₂.2,
    integral_add (integrable_const _) hl, integral_const,probReal_univ,one_smul] at hr
  have h₃ := (abs_le.mp (H.distribution ha hL hn hb (x+d))).2
  have h₄ := (abs_le.mp (H.distribution ha hL hn hb (x-d))).1
  have hu : clip (x+d) ≤ x+d := (min_le_right ..).trans
    (max_le (add_nonneg hx.1 hd) le_rfl)
  have hf : x-d ≤ clip (x-d) := le_min (by linarith [hx.2]) (le_max_right ..)
  have hh := H.late_le (level_mem hL hx) hn
  have hv := H.nondegenerate
  have hk := H.nonneg
  have hq : 0 ≤ residual K v L n := by unfold residual; positivity
  have hd' : (log (charge a K n)+K)/L = d + K/L := add_div _ _ _
  unfold budget
  linarith only [hr,h₃,h₄,hu,hf,hh,hq,hd',div_nonneg hk hL.le,hd]

assert_kernel_only Clock.approx_error
end TetraStereo.Engine.RingSaddle.SplitExit
