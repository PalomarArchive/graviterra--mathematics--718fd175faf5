module

public import TetraStereo.KernelOnly
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Passing a quadratic testing bound from every finite record to a full observation
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.GaussianBound

open MeasureTheory ProbabilityTheory


variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma sub_continuous (h : ν ≤ μ) :
    Continuous (fun s : MeasuredSets μ => ν.real s) := by
  let f : MeasuredSets μ → MeasuredSets ν := fun s => ⟨s.1, s.2⟩
  have hf : LipschitzWith 1 f := by
    intro s t
    rw [ENNReal.coe_one, one_mul]
    exact Measure.le_iff'.mp h _
  exact (MeasuredSets.lipschitzWith_measureReal (μ := ν)).continuous.comp hf.continuous

theorem dominates {B : ℝ} (h : ∀ A, MeasurableSet A → ν.real A ^ 2 ≤ B * μ.real A) :
    ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA e => ?_
  apply (measureReal_eq_zero_iff (measure_ne_top ν A)).mp
  have hh := h A hA
  rw [(measureReal_eq_zero_iff (measure_ne_top μ A)).mpr e, mul_zero] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))


/-- A uniform finite-sample test bound gives the same bound for every measurable record event.
There is no countability restriction on the index set. -/
theorem of_cylinders {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {P Q : Measure (∀ i, α i)} [IsFiniteMeasure P] [IsFiniteMeasure Q] {B : ℝ}
    (h : ∀ (I : Finset ι) (A : Set (∀ i : I, α i)), MeasurableSet A →
      (P.map I.restrict).real A ^ 2 ≤ B * (Q.map I.restrict).real A)
    (A : Set (∀ i, α i)) (hA : MeasurableSet A) : P.real A ^ 2 ≤ B * Q.real A := by
  let T := MeasuredSets (P + Q)
  have hp := sub_continuous (show P ≤ P + Q from Measure.le_iff'.mpr fun s => by simp)
  have hq := sub_continuous (show Q ≤ P + Q from Measure.le_iff'.mpr fun s => by simp)
  have hc : IsClosed {s : T | P.real s ^ 2 ≤ B * Q.real s} :=
    isClosed_le (hp.pow 2) (continuous_const.mul hq)
  have hd := dense_of_generateFrom_isSetRing (μ := P + Q)
    (isSetRing_measurableCylinders (α := α))
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders α), by simp⟩ generateFrom_measurableCylinders.symm
  refine closure_minimal ?_ hc (hd ⟨A,hA⟩)
  intro s hs
  obtain ⟨I,U,hU,he⟩ := (mem_measurableCylinders _).mp hs
  change P.real (s : Set _) ^ 2 ≤ B * Q.real (s : Set _)
  have e := h I U hU
  rw [map_measureReal_apply (Finset.measurable_restrict I) hU,
      map_measureReal_apply (Finset.measurable_restrict I) hU] at e
  rw [he]
  exact e

assert_kernel_only dominates
assert_kernel_only of_cylinders

end TetraStereo.Engine.RingSaddle.GaussianBound
end
