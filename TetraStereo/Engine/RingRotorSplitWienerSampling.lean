module

public import TetraStereo.Engine.RingRotorSplitWienerSeen

@[expose] public section

/-!
# Brownian motion at successive first range times

The full filtration at the earlier time is allowed. The proof uses only
the primitive Brownian hypotheses and the two bounded stopped values.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d : ℝ}

theorem Known.later {τ σ : Ω → ℝ} {D G : Set Ω} (h : Known ℱ τ D E)
    (hσ : Stop ℱ σ G) (ho : Before τ D σ G) : Known ℱ σ G E := by
  intro t ht
  have he : reached σ G t ∩ E = reached σ G t ∩ (reached τ D t ∩ E) := by
    ext ω
    exact ⟨fun hw => ⟨hw.1,ho _ ht hw.1,hw.2⟩,fun hw => ⟨hw.1,hw.2.2⟩⟩
  rw [he]
  exact (hσ.visible _ ht).inter (h _ ht)

theorem Known.inter {τ : Ω → ℝ} {D F : Set Ω} (h : Known ℱ τ D E)
    (hf : Known ℱ τ D F) : Known ℱ τ D (E ∩ F) := by
  intro t ht
  rw [← inter_self (reached τ D t),inter_inter_inter_comm]
  exact (h _ ht).inter (hf _ ht)

theorem Process.value_bound (H : Process μ ℱ B) (hc : 0 ≤ c) (ω : Ω) :
    |B (time B c ω) ω| ≤ c := by
  by_cases hw : ω ∈ arrived B c
  · have h := H.range_bound hc ((H.range_stop c).nonnegative ω hw) ω
    have hm : ω ∈ reached (time B c) (arrived B c) (time B c ω) := ⟨hw,le_refl (time B c ω)⟩
    rwa [cap,ite_eq_left hm] at h
  · rwa [time_off hw,H.start,abs_zero]

variable [IsProbabilityMeasure μ]

theorem Process.value_integrable (H : Process μ ℱ B) (hc : 0 ≤ c) :
    Integrable (fun ω => B (time B c ω) ω) μ :=
  Integrable.of_bound (H.value_meas _).aestronglyMeasurable c
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (H.value_bound hc ω))

theorem Process.range_sampling (H : Process μ ℱ B) (hc : 0 ≤ c) (hd : c ≤ d)
    (he : Known ℱ (time B c) (arrived B c) E) :
    (∫ ω in E, B (time B d ω) ω ∂μ) = ∫ ω in E, B (time B c ω) ω ∂μ := by
  have hd' := hc.trans hd
  exact (H.fair.nested (H.range_stop c) (H.range_stop d) (H.range_before hd) he
    (H.arrival hd') (show 0 < d+1 by positivity)
    (fun _ => Eventually.of_forall fun ω => (H.range_bound hd' (by positivity) ω).trans_lt
      (lt_add_one _))
    (fun _ => Eventually.of_forall fun ω => ((H.range_bound hc (by positivity) ω).trans hd).trans_lt
      (lt_add_one _))).symm

theorem Process.range_mean (H : Process μ ℱ B) (hc : 0 ≤ c) :
    (∫ ω, B (time B c ω) ω ∂μ) = 0 := by
  have he := H.range_sampling (le_refl 0) hc (H.range_stop 0).known_univ
  have hz (ω : Ω) := abs_nonpos_iff.mp (H.value_bound (le_refl 0) ω)
  simpa only [setIntegral_univ,hz,integral_zero] using he

assert_kernel_only Process.range_sampling
assert_kernel_only Process.range_mean
end TetraStereo.Engine.RingSaddle.Wiener
