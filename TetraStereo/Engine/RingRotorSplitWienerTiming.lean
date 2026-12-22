module

public import TetraStereo.Engine.RingRotorSplitWienerSampling
public import TetraStereo.Engine.RingRotorSplitClockForecast

@[expose] public section

/-!
# Removing the deterministic time cutoff in the stopped square identity

The optional identity on bounded horizons gives the truncated mean as a
second moment. That moment converges by the spatial bound. Fatou and then
dominated convergence recover integrability and the exact mean of the time.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {τ : Ω → ℝ} {D : Set Ω} {c : ℝ}

theorem Process.stop_time (H : Process μ ℱ B) (h : Stop ℱ τ D)
    (hb : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ, |B (cap τ D t ω) ω| ≤ c) :
    Integrable τ μ ∧ (∫ ω, τ ω ∂μ) = ∫ ω, B (τ ω) ω ^ 2 ∂μ := by
  have hd := H.finite h hb
  let V (n : ℕ) := cap τ D n
  have hi (n : ℕ) : Integrable (V n) μ := Integrable.of_bound
    ((h.meas_cap (show 0 ≤ (n:ℝ) by positivity)).mono (ℱ.le _) le_rfl).aestronglyMeasurable n (by
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_of_nonneg (h.cap_mem (by positivity) ω).1]
      exact (h.cap_mem (by positivity) ω).2)
  have he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, V n ω = τ ω := by
    filter_upwards [hd] with ω hw
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ ω))] with n hn
    exact ite_eq_left (show ω ∈ reached τ D n from ⟨hw,hn⟩)
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop (𝓝 (τ ω)) := by
    filter_upwards [he] with ω hw
    exact tendsto_const_nhds.congr' (hw.mono fun _ hn => hn.symm)
  have hm : AEMeasurable τ μ := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hi n).aemeasurable) ht
  have hl : Tendsto (fun n => ∫ ω, V n ω ∂μ) atTop
      (𝓝 (∫ ω, B (τ ω) ω ^ 2 ∂μ)) := by
    have heq (n : ℕ) := H.square_stop h (show 0 ≤ (n:ℝ) by positivity) (hb _ (by positivity))
    unfold V
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun _ => c^2) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hp := (h.sample (show 0 ≤ (n:ℝ) by positivity) H.adapted H.continuous).mono
        (ℱ.le _) le_rfl
      exact (hp.pow_const 2).aestronglyMeasurable
    · intro n
      filter_upwards [hb n (by positivity)] with ω hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (hw.trans (le_abs_self _))
    · filter_upwards [he] with ω hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with n hn
      rw [show cap τ D n ω = τ ω from hn]
  have hz : ∀ᵐ ω ∂μ, 0 ≤ τ ω := hd.mono (fun ω hw => h.nonnegative ω hw)
  have hu := Clock.integrable_limit hm hz hi (fun _ ω => (h.cap_mem (by positivity) ω).1) ht hl
  refine ⟨hu,tendsto_nhds_unique ?_ hl⟩
  refine tendsto_integral_of_dominated_convergence τ (fun n => (hi n).1) hu ?_ ht
  intro n
  filter_upwards [hd] with ω hw
  unfold V
  rw [Real.norm_eq_abs,abs_of_nonneg (h.cap_mem (by positivity) ω).1]
  by_cases hh : τ ω ≤ n
  · exact (show cap τ D n ω = τ ω from ite_eq_left ⟨hw,hh⟩).le
  · exact (h.cap_mem (by positivity) ω).2.trans (le_of_not_ge hh)

theorem Process.range_square (H : Process μ ℱ B) (hc : 0 ≤ c) :
    Integrable (time B c) μ ∧
    (∫ ω, time B c ω ∂μ) = ∫ ω, B (time B c ω) ω ^ 2 ∂μ :=
  H.stop_time (H.range_stop c) (fun _ ht => Eventually.of_forall (H.range_bound hc ht))

assert_kernel_only Process.range_square
end TetraStereo.Engine.RingSaddle.Wiener
