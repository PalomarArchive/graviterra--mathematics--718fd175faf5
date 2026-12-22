module

public import TetraStereo.Engine.RingRotorSplitExtremaTransfer
public import TetraStereo.Engine.RingRotorSplitPoissonBrownianEvents
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

/-!
# Changing data fields in the conditional time forecasts
Trace equality provides genuinely curve-measurable versions of the three
forecasts. The final result remains conditional on two Laplace identities
tested only against events of the original upper record curve.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock Predict

variable {Ω : Type*} {C : ℝ} {B : ℝ → Ω → ℝ}

private theorem change_version {G : Set Ω} {A D : MeasurableSpace Ω}
    (h : MeasurableSpace.comap (Subtype.val : G → Ω) A =
      MeasurableSpace.comap (Subtype.val : G → Ω) D)
    {f : Ω → ℝ} (hf : StronglyMeasurable[A] f) :
    ∃ g : Ω → ℝ, StronglyMeasurable[D] g ∧ ∀ ω ∈ G, f ω = g ω := by
  let i : G → Ω := Subtype.val
  have hm : StronglyMeasurable[MeasurableSpace.comap i A] (f ∘ i) :=
    hf.comp_measurable (comap_measurable i)
  change MeasurableSpace.comap i A = MeasurableSpace.comap i D at h
  rw [h] at hm
  obtain ⟨g,hg,he⟩ := hm.exists_eq_measurable_comp
  exact ⟨g,hg,fun ω hw => congrFun he ⟨ω,hw⟩⟩

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  [IsProbabilityMeasure μ] {T f : Ω → ℝ}

theorem Process.curve_forecast (P : Process μ ℱ B) (hc : 0 < C)
    (h : Forecast μ (switchData B C) T f) :
    ∃ g, f =ᵐ[μ] g ∧ Forecast μ (curveData B C) T g ∧
      Predict.gain μ T g = Predict.gain μ T f := by
  obtain ⟨G,_,hG,he⟩ := P.common_event
  obtain ⟨g,hg,hfg⟩ := change_version (he C hc).symm h.seen
  have heq : f =ᵐ[μ] g := hG.mono hfg
  refine ⟨g,heq,⟨(P.curve_le_history C).trans (P.history_sub C),h.target,
    h.pred.ae_eq heq,hg,?_⟩,?_⟩
  · intro H hm hi
    obtain ⟨K,hK,hHK⟩ := change_version (he C hc) hm
    refine (integral_congr_ae ?_).trans (h.tested K hK (hi.ae_eq (hG.mono hHK)))
    filter_upwards [hG] with ω hw
    rw [hfg ω hw,hHK ω hw]
  · have hr : risk μ T g = risk μ T f := by
      apply integral_congr_ae
      filter_upwards [heq] with ω hw
      rw [hw]
    rw [Predict.gain,Predict.gain,hr]

/-- Event tests with no access to the larger stopping-time history. -/
def CurveEventLaw (μ : Measure Ω) (B : ℝ → Ω → ℝ) (C : ℝ) (T : Ω → ℝ) (D : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ A : Set Ω, MeasurableSet[curveData B C] A →
    (∫ ω in A, Real.exp (-(s*T ω)) ∂μ) =
      ∫ ω in A, lap (rates D (ranges B C) ω) s ∂μ

theorem Process.events_iff (P : Process μ ℱ B) (hc : 0 < C) (T : Ω → ℝ) (D : ℝ) :
    CurveEventLaw μ B C T D ↔ EventLaw μ B C T D :=
  forall_congr' fun _ => forall_congr' fun _ => P.curve_test_iff hc _ _

/-- Optimality for all square-integrable curve predictors. The two
conditional transform hypotheses are explicit. -/
theorem Process.curve_prediction (P : Process μ ℱ B) (hc : 0 < C)
    (ht : CurveEventLaw μ B C (time B C) C)
    (hu : CurveEventLaw μ B C (earlier B C) 0) :
    let Q := quadratic (ranges B C)
    ∃ a b c : Ω → ℝ, Predict.cert C Q =ᵐ[μ] a ∧ Predict.early Q =ᵐ[μ] b ∧
      Predict.launch C Q (bit (endingHigh B C)) =ᵐ[μ] c ∧
      Forecast μ (curveData B C) (time B C) a ∧
      Forecast μ (curveData B C) (earlier B C) b ∧
      Forecast μ (curveData B C) (maximumTime B C) c ∧
      Predict.gain μ (time B C) a = 1/3 ∧
      Predict.gain μ (earlier B C) b = 5/7 ∧
      Predict.gain μ (maximumTime B C) c = 5/8 := by
  obtain ⟨h₁,h₂⟩ := P.transforms hc ((P.events_iff hc _ _).mp ht) ((P.events_iff hc _ _).mp hu)
  obtain ⟨ft,fu,fx,_,_,_,gt,gu,gx⟩ := P.prediction hc h₁ h₂
  obtain ⟨a,ha,fa,ga⟩ := P.curve_forecast hc ft
  obtain ⟨b,hb,fb,gb⟩ := P.curve_forecast hc fu
  obtain ⟨c,hc',fc,gc⟩ := P.curve_forecast hc fx
  exact ⟨a,b,c,ha,hb,hc',fa,fb,fc,ga.trans gt,gb.trans gu,gc.trans gx⟩

assert_kernel_only Process.curve_forecast
assert_kernel_only Process.events_iff
assert_kernel_only Process.curve_prediction
end TetraStereo.Engine.RingSaddle.Wiener
end
