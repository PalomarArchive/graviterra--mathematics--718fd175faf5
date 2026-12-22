module

public import TetraStereo.Engine.RingRotorSplitPopulation

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory

namespace ExactLaunch

open TetraStereo.Engine.RingSaddle TetraStereo.Engine.RingSaddle.Split

/-- Pairwise equivalence or singularity, simultaneous recovery, the criterion
for measurable launch observables and the extension to independent ensembles. -/
theorem classification {ι : Type*} [Finite ι] (S : Schedule ι) (hm : S.Regular)
    {Y : Type*} [MeasurableSpace Y] :
    (∀ x y : Phase ι,
      ((S.law x ≪ S.law y ∧ S.law y ≪ S.law x) ↔ S.kept x = S.kept y) ∧
      (S.law x ⟂ₘ S.law y ↔ S.kept x ≠ S.kept y)) ∧
    (∃ D : (ℕ → ι → ℝ) → ({i // S.visible i} → ℝ), Measurable D ∧
      ∀ᵐ w ∂GaussianBound.white (ι × ℕ), ∀ u, D (S.positions u w) = S.kept u) ∧
    (∀ f : Phase ι → Y, Measurable f →
      ((∃ D : (ℕ → ι → ℝ) → Y, Measurable D ∧ ∀ u, ∀ᵐ q ∂S.law u, D q = f u) ↔
        ∀ u v, S.kept u = S.kept v → f u = f v)) ∧
    (∀ π ρ : Measure (Phase ι), SFinite π → SFinite ρ →
      (S.population π ≪ S.population ρ ↔ π.map S.kept ≪ ρ.map S.kept) ∧
      (S.population π ⟂ₘ S.population ρ ↔ π.map S.kept ⟂ₘ ρ.map S.kept)) := by
  refine ⟨?_, S.universal_decoder hm, fun _ hf => S.recoverable_iff hm hf, ?_⟩
  · intro x y
    obtain ⟨e, h⟩ := S.kept_iff x y hm
    exact ⟨⟨fun t => e.mp t.1, fun t => ⟨e.mpr t, (S.kept_iff y x hm).1.mpr t.symm⟩⟩, h⟩
  · intro π ρ hπ hρ
    exact S.ensemble hm π ρ

end ExactLaunch
