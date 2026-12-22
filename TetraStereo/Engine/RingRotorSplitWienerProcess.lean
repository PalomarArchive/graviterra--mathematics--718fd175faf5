module

public import TetraStereo.Engine.RingRotorSplitWienerNested
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-!
# Brownian martingales from the increment laws

We work with continuous versions. Times below zero are ignored. The only
distributional input is that each future increment is Gaussian and independent
of the present sigma field, expressed through all its real observables.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

structure Process (μ : Measure Ω) (ℱ : Filtration ℝ m) (B : ℝ → Ω → ℝ) : Prop where
  start : ∀ ω, B 0 ω = 0
  adapted : ∀ t, 0 ≤ t → Measurable[ℱ t] (B t)
  continuous : ∀ ω, Continuous (fun t => B t ω)
  increments : ∀ s t, 0 ≤ s → s ≤ t →
    μ.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t-s).toNNReal
  independent : ∀ s t, 0 ≤ s → s ≤ t → ∀ Y : Ω → ℝ, Measurable[ℱ s] Y →
    IndepFun Y (fun ω => B t ω - B s ω) μ

theorem Process.meas (H : Process μ ℱ B) (ht : 0 ≤ t) : Measurable (B t) :=
  (H.adapted _ ht).mono (ℱ.le _) le_rfl

theorem Process.gaussian (H : Process μ ℱ B) (ht : 0 ≤ t) :
    μ.map (B t) = gaussianReal 0 t.toNNReal := by
  simpa only [H.start,sub_zero] using H.increments _ _ le_rfl ht

theorem moments {X : Ω → ℝ} (hm : Measurable X) (ht : 0 ≤ t)
    (hg : μ.map X = gaussianReal 0 t.toNNReal) :
    MemLp X 2 μ ∧ (∫ ω, X ω ∂μ) = 0 ∧ (∫ ω, X ω ^ 2 ∂μ) = t := by
  have hi : MemLp id 2 (μ.map X) := by
    rw [hg]
    exact memLp_id_gaussianReal' _ (by norm_num)
  have hz : (∫ ω, X ω ∂μ) = 0 := by
    have h := integral_id_gaussianReal (μ := 0) (v := t.toNNReal)
    rw [← hg,integral_map hm.aemeasurable measurable_id'.aestronglyMeasurable] at h
    exact h
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := t.toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal,
    Real.coe_toNNReal _ ht,← hg,integral_map hm.aemeasurable (by fun_prop)] at hv
  exact ⟨hi.comp_of_map hm.aemeasurable,hz,by simpa only [sub_zero] using hv⟩


theorem Process.factor (H : Process μ ℱ B) (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[ℱ s] A) {Y : Ω → ℝ} (hy : Measurable[ℱ s] Y)
    {k : ℝ → ℝ} (hk : Measurable k) :
    (∫ ω in A, Y ω * k (B t ω - B s ω) ∂μ) =
      (∫ ω in A, Y ω ∂μ) * (∫ ω, k (B t ω - B s ω) ∂μ) := by
  have h := (H.independent _ _ hs hst (A.indicator Y) (hy.indicator ha)).comp measurable_id hk
  have hm := ℱ.le s _ ha
  rw [← integral_indicator hm,← integral_indicator hm]
  simp_rw [indicator_mul_left A Y (fun ω => k (B t ω - B s ω))]
  exact h.integral_fun_mul_eq_mul_integral
    ((hy.mono (ℱ.le _) le_rfl).indicator hm).aestronglyMeasurable
    (hk.comp ((H.meas (hs.trans hst)).sub (H.meas hs))).aestronglyMeasurable

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem Process.lp (H : Process μ ℱ B) (ht : 0 ≤ t) : MemLp (B t) 2 μ :=
  (moments (H.meas ht) ht (H.gaussian ht)).1

theorem Process.fair (H : Process μ ℱ B) : Fair μ ℱ B := by
  have hi (u : ℝ) (hu : 0 ≤ u) := (H.lp hu).integrable (by norm_num)
  refine ⟨H.adapted,H.continuous,hi,?_⟩
  intro s t hs hst A ha
  have ht := hs.trans hst
  have hd := moments (X := fun ω => B t ω - B s ω) ((H.meas ht).sub (H.meas hs)) (sub_nonneg.mpr hst)
    (H.increments _ _ hs hst)
  have hx := H.factor hs hst ha (measurable_const (a := (1:ℝ))) (measurable_id (α := ℝ))
  simp only [id_eq,one_mul,hd.2.1,mul_zero,integral_sub (hi t ht).integrableOn
    (hi s hs).integrableOn] at hx
  exact (sub_eq_zero.mp hx).symm

def square (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) := (B t ω)^2 - t

theorem Process.square_fair (H : Process μ ℱ B) : Fair μ ℱ (square B) := by
  have hi (u : ℝ) (hu : 0 ≤ u) : Integrable (square B u) μ :=
    (H.lp hu).integrable_sq.sub (integrable_const _)
  refine ⟨fun u hu => ((H.adapted _ hu).pow_const 2).sub measurable_const,
    fun ω => ((H.continuous ω).pow 2).sub continuous_id,hi,?_⟩
  intro s t hs hst A ha
  have ht := hs.trans hst
  let Y := fun ω => B t ω - B s ω
  have hd := moments (X := fun ω => B t ω - B s ω) ((H.meas ht).sub (H.meas hs)) (sub_nonneg.mpr hst)
    (H.increments _ _ hs hst)
  have hx : (∫ ω in A, B s ω * Y ω ∂μ) = 0 := by
    have h := H.factor hs hst ha (H.adapted _ hs) (measurable_id (α := ℝ))
    simpa only [id_eq,hd.2.1,mul_zero] using h
  have hy : (∫ ω in A, Y ω ^ 2 ∂μ) = μ.real A * (t-s) := by
    have h := H.factor hs hst ha (measurable_const (a := (1:ℝ)))
      (show Measurable (fun x : ℝ => x^2) by fun_prop)
    simpa only [one_mul,hd.2.2,setIntegral_const,smul_eq_mul,mul_one] using h
  have hm : Integrable (fun ω => B s ω * Y ω) μ := (H.lp hs).integrable_mul hd.1
  have hn : Integrable (fun ω => Y ω ^ 2) μ := hd.1.integrable_sq
  have he : square B t = (fun ω => square B s ω + 2*(B s ω*Y ω) + Y ω ^ 2 - (t-s)) := by
    funext ω
    unfold square Y
    ring
  have ha' : Integrable (fun ω => square B s ω + 2*(B s ω*Y ω)) μ := (hi _ hs).add (hm.const_mul 2)
  have hb' : Integrable (fun ω => square B s ω + 2*(B s ω*Y ω) + Y ω^2) μ := ha'.add hn
  rw [he,integral_sub hb'.integrableOn
    (integrable_const _),integral_add ha'.integrableOn hn.integrableOn,
    integral_add (hi _ hs).integrableOn (hm.const_mul 2).integrableOn,
    integral_const_mul,hx,hy,setIntegral_const,smul_eq_mul]
  ring

assert_kernel_only Process.fair
assert_kernel_only Process.square_fair
end TetraStereo.Engine.RingSaddle.Wiener
