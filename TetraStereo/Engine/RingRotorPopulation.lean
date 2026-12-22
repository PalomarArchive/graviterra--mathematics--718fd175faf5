module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorReadLaw

@[expose] public section

/-!
# Passing a point-launch classification to arbitrary population laws
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.ReadLaw


open MeasureTheory
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace W]
  {F : X × Y → W} {H : X → Z} {G : Z × Y → W} {D : W → Z}
  {τ : Measure Y} [IsProbabilityMeasure τ] (μ ν : Measure X) [SFinite μ] [SFinite ν]

omit [SFinite μ] in
/-- Replace each conditional experiment by another with the same null sets.
The replacement only consults the smaller statistic. -/
theorem substitute (hF : Measurable F) (hH : Measurable H) (hG : Measurable G)
    (hc : ∀ x, τ.map (fun y => F (x,y)) ≪ τ.map (fun y => G (H x,y)) ∧
      τ.map (fun y => G (H x,y)) ≪ τ.map (fun y => F (x,y))) :
    (μ.prod τ).map F ≪ ((μ.map H).prod τ).map G ∧
    ((μ.map H).prod τ).map G ≪ (μ.prod τ).map F := by
  have he := Measure.map_prod_map μ τ hH measurable_id
  rw [Measure.map_id] at he
  rw [he, Measure.map_map hG (hH.prodMap measurable_id)]
  have hh := hG.comp (hH.prodMap (measurable_id (α := Y)))
  have hzero (s) (hs : MeasurableSet s) :
      (μ.prod τ).map F s = 0 ↔ (μ.prod τ).map (G ∘ Prod.map H id) s = 0 := by
    rw [Measure.map_apply hF hs, Measure.map_apply hh hs,
      Measure.measure_prod_null (hF hs), Measure.measure_prod_null (hh hs)]

    refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
    have hm : Measurable (fun y => F (x,y)) := hF.comp (measurable_const.prodMk measurable_id)
    have hk : Measurable (fun y => G (H x,y)) := hG.comp (measurable_const.prodMk measurable_id)
    have h : τ.map (fun y => F (x,y)) s = 0 ↔ τ.map (fun y => G (H x,y)) s = 0 :=
      ⟨fun a => (hc x).2 a, fun a => (hc x).1 a⟩
    rw [Measure.map_apply hm hs, Measure.map_apply hk hs] at h
    exact h
  exact ⟨Measure.AbsolutelyContinuous.mk (fun _ hs => (hzero _ hs).mpr),
    Measure.AbsolutelyContinuous.mk (fun _ hs => (hzero _ hs).mp)⟩

/-- The classification applies also to overlapping populations, including singular
laws on lower-dimensional surfaces. The first implication concerns one-sided
absolute continuity and the second concerns perfect discrimination. -/
theorem populations (hF : Measurable F) (hH : Measurable H) (hG : Measurable G)
    (hD : Measurable D)
    (hc : ∀ x, τ.map (fun y => F (x,y)) ≪ τ.map (fun y => G (H x,y)) ∧
      τ.map (fun y => G (H x,y)) ≪ τ.map (fun y => F (x,y)))
    (hd : ∀ᵐ y ∂τ, ∀ z, D (G (z,y)) = z) :
    ((μ.prod τ).map F ≪ (ν.prod τ).map F ↔ μ.map H ≪ ν.map H) ∧
    ((μ.prod τ).map F ⟂ₘ (ν.prod τ).map F ↔ μ.map H ⟂ₘ ν.map H) := by

  have hyp (π : Measure X) [SFinite π] : Input G D τ (π.map H) ((π.map H).prod τ) := by
    refine ⟨.rfl, .rfl, ?_⟩
    exact (Measure.quasiMeasurePreserving_snd.ae hd).mono fun p hp => hp p.1
  obtain ⟨ma,mb⟩ := substitute μ hF hH hG hc
  obtain ⟨na,nb⟩ := substitute ν hF hH hG hc
  rw [← ac_iff hG hD (hyp μ) (hyp ν), ← singular_iff hG hD (hyp μ) (hyp ν)]
  exact ⟨⟨fun h => mb.trans (h.trans na), fun h => ma.trans (h.trans nb)⟩,
    ⟨fun h => h.mono_ac mb nb, fun h => h.mono_ac ma na⟩⟩

assert_kernel_only substitute
assert_kernel_only populations

end TetraStereo.Engine.RingSaddle.ReadLaw
end
