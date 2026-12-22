module

public import TetraStereo.KernelOnly
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.MutuallySingular

@[expose] public section

/-!
# Which null events survive a partial record?

The observable record `F (x,y)` determines `x` almost surely by a common
decoder `D`. Each launch has its own joint law and its own reference law
on `X`. The joint law need only have the same null sets as a product
with a common auxiliary probability measure. In particular, dependence
between the two actual inputs is allowed.
-/
set_option autoImplicit false
open MeasureTheory
namespace TetraStereo.Engine.RingSaddle.ReadLaw

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The assumptions on a single launch. The exceptional set for recovery
may depend on the launch. -/
structure Input (F : X × Y → Z) (D : Z → X) (τ : Measure Y)
    (π : Measure X) (μ : Measure (X × Y)) : Prop where
  toProd : μ ≪ π.prod τ
  ofProd : π.prod τ ≪ μ
  recover : D ∘ F =ᵐ[μ] Prod.fst

variable {F : X × Y → Z} {D : Z → X} {τ : Measure Y} [IsProbabilityMeasure τ]
  {π₁ π₂ : Measure X} {μ ν : Measure (X × Y)}

/-- The decoded law has exactly the reference null sets. -/
theorem Input.decode (left : Input F D τ π₁ μ) (hF : Measurable F) (hD : Measurable D) :
    (μ.map F).map D ≪ π₁ ∧ π₁ ≪ (μ.map F).map D := by
  rw [Measure.map_map hD hF, Measure.map_congr left.recover]
  have h₁ := left.toProd.map measurable_fst
  have h₂ := left.ofProd.map measurable_fst
  rw [measurePreserving_fst.map_eq] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem lift_ac (left : Input F D τ π₁ μ) (hF : Measurable F)
    {σ : Measure X} (h : σ ≪ π₁) : (σ.prod τ).map F ≪ μ.map F :=
  ((h.prod (Measure.AbsolutelyContinuous.refl τ)).trans left.ofProd).map hF

/-- One-sided transfer of null events. This also detects cases in which
one launch admits an event that is impossible for the other. -/
theorem ac_iff (hF : Measurable F) (hD : Measurable D)
    (left : Input F D τ π₁ μ) (right : Input F D τ π₂ ν) :
    μ.map F ≪ ν.map F ↔ π₁ ≪ π₂ := by
  constructor
  · intro h
    exact (left.decode hF hD).2.trans ((h.map hD).trans (right.decode hF hD).1)
  · intro h
    exact (left.toProd.map hF).trans (lift_ac right hF h)

/-- The two records have the same null events exactly when the two
reference measures do. -/
theorem equiv_iff (hF : Measurable F) (hD : Measurable D)
    (left : Input F D τ π₁ μ) (right : Input F D τ π₂ ν) :
    (μ.map F ≪ ν.map F ∧ ν.map F ≪ μ.map F) ↔ (π₁ ≪ π₂ ∧ π₂ ≪ π₁) :=
  and_congr (ac_iff hF hD left right) (ac_iff hF hD right left)

/-- A measurable record event separates the launches almost surely
exactly when a measurable event on the recovered coordinate does. -/
theorem singular_iff (hF : Measurable F) (hD : Measurable D)
    (left : Input F D τ π₁ μ) (right : Input F D τ π₂ ν) :
    μ.map F ⟂ₘ ν.map F ↔ π₁ ⟂ₘ π₂ := by
  constructor
  · intro h
    -- Any common part lifts to a common absolutely continuous measure.
    apply Measure.mutuallySingular_of_disjoint
    intro σ h₁ h₂
    have hz := (Measure.MutuallySingular.self_iff _).mp (h.mono_ac
      (lift_ac left hF h₁.absolutelyContinuous) (lift_ac right hF h₂.absolutelyContinuous))
    have hz' := (Measure.map_eq_zero_iff hF.aemeasurable).mp hz
    have proj : (σ.prod τ).map Prod.fst = σ := measurePreserving_fst.map_eq
    rw [hz', Measure.map_zero] at proj
    exact proj.ge
  · intro h
    -- Pull a separating event back along the shared decoder.
    obtain ⟨s, hs, hμ, hν⟩ := h.mono_ac (left.decode hF hD).1 (right.decode hF hD).1
    rw [Measure.map_apply hD hs] at hμ
    rw [Measure.map_apply hD hs.compl, Set.preimage_compl] at hν
    exact ⟨D ⁻¹' s, hD hs, hμ, hν⟩

assert_kernel_only Input.decode
assert_kernel_only ac_iff
assert_kernel_only equiv_iff
assert_kernel_only singular_iff
end TetraStereo.Engine.RingSaddle.ReadLaw
