module

public import TetraStereo.Engine.RingRotorSplitPoissonBrownianPrediction
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-!
# Reducing the time forecasts to two conditional identities on events

The random range of the last turn need not be a stopping level. Its time
is measurable up to null sets by left approximation with deterministic
levels. This leaves only the conditional transform on switch events.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {C D : ℝ} {T : Ω → ℝ} [IsProbabilityMeasure μ]

def EventLaw (μ : Measure Ω) (B : ℝ → Ω → ℝ) (C : ℝ) (T : Ω → ℝ) (D : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ A : Set Ω, MeasurableSet[switchData B C] A →
    (∫ ω in A, Real.exp (-(s*T ω)) ∂μ) =
      ∫ ω in A, lap (rates D (ranges B C) ω) s ∂μ

namespace Process

theorem time_at_range (P : Process μ ℱ B) {R : Ω → ℝ}
    (hm : Measurable R) (hp : ∀ᵐ ω ∂μ, 0 < R ω) :
    AEMeasurable (fun ω => time B (R ω) ω) μ := by
  let z (n : ℕ) (ω : Ω) := time B ((⌊(n:ℝ)*R ω⌋₊ : ℝ)/n - 1/n) ω
  refine aemeasurable_of_tendsto_metrizable_ae' (f := z) ?_ ?_
  · intro n
    have h : Measurable (fun p : ℕ × Ω => time B ((p.1:ℝ)/n - 1/n) p.2) :=
      measurable_from_prod_countable_right fun i => P.time_meas ((i:ℝ)/n - 1/n)
    exact (h.comp (((measurable_const.mul hm).nat_floor).prodMk measurable_id)).aemeasurable
  · filter_upwards [P.path,hp] with ω hw hω
    exact (hw.hit_left hω).comp (Switch.left_grid hω)

theorem earlier_meas (P : Process μ ℱ B) (hc : 0 < C) : AEMeasurable (earlier B C) μ := by
  have h := P.restart hc
  exact (P.time_at_range ((measurable_pi_apply 0).comp h.orig)
    ((h.valid hc).mono fun _ hw => hw.positive 0)).congr
      ((P.last_turn hc).mono fun _ hw => hw.1.symm)

theorem of_events (P : Process μ ℱ B) (hc : 0 < C) (ht : AEMeasurable T μ)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ T ω) (h : EventLaw μ B C T D) :
    Transform μ (switchData B C) T (rates D (ranges B C)) := by
  have hr := P.data_restart hc
  have hs (s : ℝ) (hs : 0 < s) :
      Measurable[switchData B C] (fun ω => lap (rates D (ranges B C) ω) s) :=
    (lap_rates_meas D hs).comp hr.meas
  refine ⟨hr.sub,ht,hp,fun s hpos => ((hs s hpos).mono hr.sub le_rfl).aemeasurable,?_⟩
  intro s hpos H hm hi
  let f := fun ω => Real.exp (-(s*T ω))
  let g := fun ω => lap (rates D (ranges B C) ω) s
  have hf : MemLp f 2 μ := by
    refine MemLp.of_bound ((aemeasurable_const.mul ht).neg.exp).aestronglyMeasurable 1 ?_
    filter_upwards [hp] with ω hw
    change ‖Real.exp _‖ ≤ (1:ℝ)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hpos.le hw)
  have hg : Integrable g μ := by
    refine Integrable.of_bound ((hs s hpos).mono hr.sub le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    have ht := lap_range (modes_pos (prepend D (ranges B C ω))) hpos
    exact (Real.norm_of_nonneg ht.1.le).trans_le ht.2
  have hfi := hf.integrable (by norm_num)
  have hh : g =ᵐ[μ] μ[f | switchData B C] :=
    ae_eq_condExp_of_forall_setIntegral_eq hr.sub hfi
      (fun _ _ _ => hg.integrableOn) (fun A ha _ => (h s hpos A ha).symm)
      (hs s hpos).stronglyMeasurable.aestronglyMeasurable
  have he := condExp_mul_of_stronglyMeasurable_right (f := f) hm
    (hf.integrable_mul hi) hfi
  change (∫ ω, (f * H) ω ∂μ) = ∫ ω, (g * H) ω ∂μ
  rw [← integral_condExp hr.sub]
  exact integral_congr_ae (he.trans (hh.symm.mul (EventuallyEq.refl _ _)))

theorem transforms (P : Process μ ℱ B) (hc : 0 < C)
    (ht : EventLaw μ B C (time B C) C) (hu : EventLaw μ B C (earlier B C) 0) :
    Transform μ (switchData B C) (time B C) (rates C (ranges B C)) ∧
      Transform μ (switchData B C) (earlier B C) (rates 0 (ranges B C)) := by
  refine ⟨P.of_events hc (P.time_meas C).aemeasurable
    (P.path.mono fun _ hw => hw.hit_nonneg _) ht,
    P.of_events hc (P.earlier_meas hc) ?_ hu⟩
  filter_upwards [P.path,P.last_turn hc] with ω hp hw
  rw [earlier,hw.1]
  exact hp.hit_nonneg _

theorem gains_of_events (P : Process μ ℱ B) (hc : 0 < C)
    (ht : EventLaw μ B C (time B C) C) (hu : EventLaw μ B C (earlier B C) 0) :
    let Q := quadratic (ranges B C)
    Predict.gain μ (time B C) (Predict.cert C Q) = 1/3 ∧
    Predict.gain μ (earlier B C) (Predict.early Q) = 5/7 ∧
    Predict.gain μ (maximumTime B C) (Predict.launch C Q (bit (endingHigh B C))) = 5/8 := by
  obtain ⟨ht',hu'⟩ := P.transforms hc ht hu
  exact (P.prediction hc ht' hu').2.2.2.2.2.2

end Process
assert_kernel_only Process.time_at_range
assert_kernel_only Process.earlier_meas
assert_kernel_only Process.of_events
assert_kernel_only Process.transforms
assert_kernel_only Process.gains_of_events
end TetraStereo.Engine.RingSaddle.Wiener
end
