module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorCylinders
public import TetraStereo.Engine.RingRotorGaussianBound

@[expose] public section

/-!
# Bounded standardized separation prevents exact discrimination from an infinite record
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.GaussianBound

open MeasureTheory ProbabilityTheory


variable {ι : Type*}

/-- White noise, indexed by any chosen set of channels and observation times. -/
abbrev white (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι => gaussianReal 0 1

def shifted (u : ι → ℝ) : Measure (ι → ℝ) :=
  (white ι).map fun x => u + x

instance (u : ι → ℝ) : IsProbabilityMeasure (shifted u) :=
  by unfold shifted; infer_instance

lemma shifted_restrict (u : ι → ℝ) (I : Finset ι) :
    (shifted u).map I.restrict = (Measure.pi fun _ : I => gaussianReal 0 1).map
      (fun x => I.restrict u + x) := by
  unfold shifted white
  rw [Measure.map_map (Finset.measurable_restrict I) (by fun_prop),
    ← Measure.infinitePi_map_restrict (fun _ : ι => gaussianReal 0 1) (I := I),
    Measure.map_map (show Measurable (fun x => I.restrict u + x) by fun_prop)
      (show Measurable (I.restrict (π := fun _ : ι => ℝ)) from Finset.measurable_restrict I)]
  rfl

def BoundedShift (h : ι → ℝ) : Prop :=
  ∃ B : ℝ, ∀ I : Finset ι, ∑ i ∈ I, h i ^ 2 ≤ B


/-- Quantitative change-of-launch bound for all record events, including tail events. -/
theorem stream_bound (u v : ι → ℝ) {B : ℝ}
    (h : ∀ I : Finset ι, ∑ i ∈ I, (u i - v i) ^ 2 ≤ B)
    (A : Set (ι → ℝ)) (hA : MeasurableSet A) :
    (shifted u).real A ^ 2 ≤ Real.exp B * (shifted v).real A := by
  refine of_cylinders ?_ A hA
  intro I U hU
  let f := fun x => I.restrict v + x
  let d := I.restrict u - I.restrict v
  have h' : ∑ i, d i ^ 2 ≤ B := by
    simpa [← Finset.univ_eq_attach, d, Finset.restrict] using
      (Finset.sum_attach I (fun i => (u i - v i) ^ 2)).le.trans (h I)
  have hf : Measurable f := by unfold f; fun_prop
  have e : (fun x => d + x) ⁻¹' (f ⁻¹' U) = (fun x => I.restrict u + x) ⁻¹' U := by
    rw [Set.preimage_preimage]
    simp [f, d, ← add_assoc]
  have he := translate_sq_le d (hf hU)
  rw [e] at he
  rw [shifted_restrict, shifted_restrict, map_measureReal_apply (by fun_prop) hU,
    map_measureReal_apply hf hU]
  exact he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h') measureReal_nonneg)

theorem stream_ac (u v : ι → ℝ) (h : BoundedShift (u - v)) : shifted u ≪ shifted v := by
  obtain ⟨B, h⟩ := h
  exact dominates (stream_bound u v h)

assert_kernel_only shifted_restrict
assert_kernel_only stream_bound
assert_kernel_only stream_ac

end TetraStereo.Engine.RingSaddle.GaussianBound
end
