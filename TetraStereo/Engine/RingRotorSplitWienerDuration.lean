module

public import TetraStereo.Engine.RingRotorSplitWienerUniform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The mean time to attain a range, by one signed layer integral

Write X for the terminal maximum, W for the terminal position. On every
unbounded path W equals X or X-c. Therefore the integral over 0 < x < X of
2W+c-2x equals W²+cW. At each fixed threshold x, the first exit calculation
makes the expected integrand including the indicator exactly c-x. A single
Fubini identity gives the mean time c²/2 without reflection or scaling.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {c x : ℝ} {ω : Ω}

def layer (B : ℝ → Ω → ℝ) (c x : ℝ) (ω : Ω) :=
  if x < topAt B c ω then 2 * B (time B c ω) ω + c - 2*x else 0

theorem Process.top_mem (H : Process μ ℱ B) (hc : 0 ≤ c) (hp : Extrema.Path (track B ω)) :
    topAt B c ω ∈ Icc 0 c := by
  have h0 : (0:ℝ) ∈ Icc 0 (Extrema.hit (track B ω) c) := ⟨le_rfl,hp.hit_nonneg c⟩
  have hz : track B ω 0 = 0 := H.start ω
  unfold topAt
  exact ⟨hz.ge.trans (hp.le_high h0),by linarith [hp.low_le h0,hp.range_eq hc]⟩

theorem Process.layer_path (H : Process μ ℱ B) (hc : 0 < c) (hp : Extrema.Path (track B ω)) :
    (∫ x in (0:ℝ)..c, layer B c x ω) = B (time B c ω) ω ^ 2 + c * B (time B c ω) ω := by
  let X := topAt B c ω
  let W := B (time B c ω) ω
  have hx : X ∈ Icc 0 c := H.top_mem hc.le hp
  have he : (fun x => layer B c x ω) = (Iio X).indicator (fun x => 2*W+c - 2*x) := by
    funext x
    simp [indicator,layer,X,W]
  have hs : Ioc (0:ℝ) c ∩ Iio X = Ioo 0 X := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hx.2⟩,h.2⟩⟩
  rw [intervalIntegral.integral_of_le hc.le,he,setIntegral_indicator measurableSet_Iio,hs,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_id.const_mul 2),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  change _ = W ^ 2 + c * W
  have hw : W = X ∨ W = X-c := by
    rcases hp.extreme hc.le with ht|ht
    · exact Or.inl ht
    · exact Or.inr (ht.trans (by unfold X topAt; linarith [hp.range_eq hc.le]))
  rcases hw with ht|ht <;> rw [ht] <;> ring

variable [IsProbabilityMeasure μ]

theorem Process.layer_mean (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c) :
    (∫ ω, layer B c x ω ∂μ) = c-x := by
  have he : layer B c x = (over B c x).indicator (fun ω => 2*B (time B c ω) ω + (c-2*x)) := by
    funext ω
    simp only [layer,indicator,over,mem_ofPred_eq]
    by_cases h : x < topAt B c ω <;> simp [h]
    ring
  have hm : MeasurableSet (over B c x) := measurableSet_lt measurable_const (H.high_meas c)
  rw [he,integral_indicator hm,integral_add ((H.value_integrable hc.le).const_mul 2).integrableOn
    (integrable_const _),integral_const_mul,H.tail_moment hc hx,setIntegral_const,
    smul_eq_mul,H.uniform hc hx]
  field_simp
  ring


theorem Process.layer_integrable (H : Process μ ℱ B) (hc : 0 < c) :
    Integrable (Function.uncurry (layer B c)) ((volume.restrict (uIoc 0 c)).prod μ) := by
  rw [uIoc_of_le hc.le]
  have hm : Measurable (Function.uncurry (layer B c)) := by
    have ht : Measurable (topAt B c) := H.high_meas c
    have hb : Measurable (fun p : ℝ × Ω => B (time B c p.2) p.2) :=
      (H.value_meas c).comp measurable_snd
    exact Measurable.ite (measurableSet_lt measurable_fst (ht.comp measurable_snd))
      (((measurable_const.mul hb).add measurable_const).sub (measurable_const.mul measurable_fst))
      measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (5*c)
  have ht : ∀ᵐ p ∂(volume.restrict (Ioc (0:ℝ) c)).prod μ, p.1 ∈ Ioc 0 c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with p hp
  rw [Real.norm_eq_abs,Function.uncurry,layer]
  split
  · have hb := abs_le.mp (H.value_bound hc.le p.2)
    exact abs_le.mpr ⟨by linarith [hb.1,hp.2],by linarith [hb.2,hp.1]⟩
  · rw [abs_zero]; positivity

theorem Process.duration (H : Process μ ℱ B) (hc : 0 < c) :
    (∫ ω, time B c ω ∂μ) = c^2 / 2 := by
  have hf := intervalIntegral_integral_swap (H.layer_integrable hc)
  have hl : (∫ x in (0:ℝ)..c, ∫ ω, layer B c x ω ∂μ) = ∫ x in (0:ℝ)..c, c-x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc.le]
    exact fun _ hx => H.layer_mean hc hx
  have hs : Integrable (fun ω => B (time B c ω) ω ^ 2) μ := by
    apply Integrable.of_bound ((H.value_meas c).pow_const 2).aestronglyMeasurable (c^2)
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((H.value_bound hc.le ω).trans (le_abs_self _))
  rw [hl,intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const,integral_id,smul_eq_mul,
    integral_congr_ae (H.path.mono fun _ hp => H.layer_path hc hp),
    integral_add hs ((H.value_integrable hc.le).const_mul c),integral_const_mul,
    H.range_mean hc.le] at hf
  rw [(H.range_square hc.le).2]
  linarith

assert_kernel_only Process.duration
end TetraStereo.Engine.RingSaddle.Wiener
