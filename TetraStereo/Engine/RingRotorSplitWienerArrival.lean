module

public import TetraStereo.Engine.RingRotorSplitWienerRange

@[expose] public section

/-!
# A stopped square identity and almost sure attainment of all ranges

The bound on the first moment is obtained before asserting finiteness.
This avoids assuming recurrence, the distribution of the maximum, or an
optional stopping theorem for unbounded stopping times.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B M : ℝ → Ω → ℝ} {τ : Ω → ℝ} {D : Set Ω} {T c R : ℝ}

theorem Stop.meas_cap (h : Stop ℱ τ D) (hT : 0 ≤ T) :
    Measurable[ℱ T] (cap τ D T) :=
  h.sample (M := fun t _ => t) hT (fun _ _ => measurable_const) (fun _ => continuous_id)

theorem Stop.meas_done (h : Stop ℱ τ D) : MeasurableSet D := by
  simpa using h.known_univ.visible_on_finite

theorem Process.range_bound (H : Process μ ℱ B) (hc : 0 ≤ c) (hT : 0 ≤ T) (ω : Ω) :
    |B (cap (time B c) (arrived B c) T ω) ω| ≤ c := by
  let t := cap (time B c) (arrived B c) T ω
  have ht : t ∈ Icc 0 T := (H.range_stop c).cap_mem hT ω
  by_contra! hh
  have hf := (H.continuous ω).abs
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ht.1 hf.continuousOn
    (show c ∈ Icc |B 0 ω| |B t ω| from ⟨by simpa [H.start] using hc,hh.le⟩)
  have hw : ω ∈ reached (time B c) (arrived B c) v :=
    (H.reached_iff _ _ _).mpr ⟨v,⟨hv.1,le_rfl⟩,0,⟨le_rfl,hv.1⟩,by
      rw [H.start,sub_zero]; exact he.ge⟩
  have ht' : t = time B c ω := ite_eq_left (reached_mono (hv.2.trans ht.2) hw)
  have heq := le_antisymm hv.2 (ht'.le.trans hw.2)
  exact hh.ne' (show |B t ω| = c by rw [← heq]; exact he)

variable [IsProbabilityMeasure μ]

theorem Fair.stopped_mean (H : Fair μ ℱ M) (h : Stop ℱ τ D) (hT : 0 ≤ T)
    (hR : 0 < R) (hb : ∀ᵐ ω ∂μ, |M (cap τ D T ω) ω| < R) :
    (∫ ω, M (cap τ D T ω) ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
  have hh := h.truncated hT
  have he := H.bounded hh hh.known_univ hT (fun ω => (h.cap_mem hT ω).2) hR hb
  simpa only [setIntegral_univ] using
    he.trans (H.fair 0 T le_rfl hT univ MeasurableSet.univ).symm

theorem Process.square_stop (H : Process μ ℱ B) (h : Stop ℱ τ D) (hT : 0 ≤ T)
    (hb : ∀ᵐ ω ∂μ, |B (cap τ D T ω) ω| ≤ c) :
    (∫ ω, cap τ D T ω ∂μ) = ∫ ω, B (cap τ D T ω) ω ^ 2 ∂μ := by
  have hh : ∀ᵐ ω ∂μ, B (cap τ D T ω) ω ^ 2 ≤ c^2 := by
    filter_upwards [hb] with ω hw
    exact sq_le_sq.mpr (hw.trans (le_abs_self _))
  have hi := (h.sample hT H.adapted H.continuous).mono (ℱ.le _) le_rfl
  have hs : Integrable (fun ω => B (cap τ D T ω) ω ^ 2) μ :=
    Integrable.of_bound (hi.pow_const 2).aestronglyMeasurable (c^2) (by
      filter_upwards [hh] with ω hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hw)
  have ht : Integrable (cap τ D T) μ := Integrable.of_bound
    ((h.meas_cap hT).mono (ℱ.le _) le_rfl).aestronglyMeasurable T (by
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_of_nonneg (h.cap_mem hT ω).1]
      exact (h.cap_mem hT ω).2)
  have he := H.square_fair.stopped_mean h hT (show 0 < c^2 + T + 1 by positivity) (by
    filter_upwards [hh] with ω hw
    unfold square
    exact abs_lt.mpr ⟨by linarith [(h.cap_mem hT ω).2,sq_nonneg (B (cap τ D T ω) ω)],
      by linarith [(h.cap_mem hT ω).1]⟩)
  simp only [square,H.start,integral_sub hs ht,zero_pow (by decide : 2 ≠ 0),sub_zero,
    integral_zero] at he
  exact (sub_eq_zero.mp he).symm


theorem Process.truncated_mean_bound (H : Process μ ℱ B) (h : Stop ℱ τ D) (hT : 0 ≤ T)
    (hb : ∀ᵐ ω ∂μ, |B (cap τ D T ω) ω| ≤ c) :
    (∫ ω, cap τ D T ω ∂μ) ≤ c^2 := by
  rw [H.square_stop h hT hb]
  have hm : (fun ω => B (cap τ D T ω) ω ^ 2) ≤ᵐ[μ] (fun _ => c^2) := by
    filter_upwards [hb] with ω hw
    exact sq_le_sq.mpr (hw.trans (le_abs_self _))
  have hi := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const _) hm
  simpa only [integral_const,probReal_univ,one_smul] using hi

theorem Process.finite (H : Process μ ℱ B) (h : Stop ℱ τ D)
    (hb : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ, |B (cap τ D t ω) ω| ≤ c) :
    ∀ᵐ ω ∂μ, ω ∈ D := by
  rw [ae_iff]
  change μ Dᶜ = 0
  by_contra hn
  have hp : 0 < μ.real Dᶜ :=
    lt_of_le_of_ne measureReal_nonneg (((measureReal_ne_zero_iff (measure_ne_top μ Dᶜ)).mpr hn).symm)
  let T := (c^2+1) / μ.real Dᶜ
  have ht : 0 ≤ T := by unfold T; positivity
  have hi : Integrable (cap τ D T) μ := Integrable.of_bound
    ((h.meas_cap ht).mono (ℱ.le _) le_rfl).aestronglyMeasurable T (by
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_of_nonneg (h.cap_mem ht ω).1]
      exact (h.cap_mem ht ω).2)
  have hl : (∫ ω, Dᶜ.indicator (fun _ => T) ω ∂μ) ≤ c^2 := by
    refine le_trans (integral_mono ((integrable_const T).indicator h.meas_done.compl) hi ?_)
      (H.truncated_mean_bound h ht (hb _ ht))
    intro ω
    by_cases hw : ω ∈ D
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hw)]
      exact (h.cap_mem ht ω).1
    · simp [indicator,hw,cap,reached]
  rw [integral_indicator h.meas_done.compl,setIntegral_const,smul_eq_mul,
    show μ.real Dᶜ * T = c^2+1 from mul_div_cancel₀ _ hp.ne'] at hl
  linarith

theorem Process.arrival (H : Process μ ℱ B) (hc : 0 ≤ c) : ∀ᵐ ω ∂μ, ω ∈ arrived B c :=
  H.finite (H.range_stop c) (fun _ ht => Eventually.of_forall (H.range_bound hc ht))

theorem Process.path (H : Process μ ℱ B) : ∀ᵐ ω ∂μ, Extrema.Path (track B ω) := by
  have hh := ae_all_iff.mpr (fun n : ℕ => H.arrival (show 0 ≤ (n:ℝ) by positivity))
  filter_upwards [hh] with ω hw
  refine ⟨H.continuous ω,fun c => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2*c)
  obtain ⟨u,hu,s,hs,h⟩ := hw n
  have he := abs_sub_le (B u ω) (B 0 ω) (B s ω)
  rw [abs_sub_comm (B 0 ω)] at he
  rcases le_total c |B u ω - B 0 ω| with hx|hx
  · exact ⟨u,hu,hx⟩
  · exact ⟨s,hs.1,show c ≤ |B s ω - B 0 ω| by linarith⟩

assert_kernel_only Process.path
assert_kernel_only Process.square_stop
end TetraStereo.Engine.RingSaddle.Wiener
