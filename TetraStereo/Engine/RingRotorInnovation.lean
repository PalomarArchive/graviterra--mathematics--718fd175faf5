module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorGaussianTest
public import TetraStereo.Engine.RingRotorGaussianStream
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# The information retained by a stream of independent Gaussian innovations
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.GaussianBound

open MeasureTheory ProbabilityTheory


variable {ι Y : Type*} [MeasurableSpace Y] {h : ι → ℝ}
  {F G : (ι → ℝ) → Y} {D : Y → ι → ℝ}

theorem bounded_iff : BoundedShift h ↔ Summable (fun i => h i ^ 2) := by
  refine ⟨fun ⟨_,hb⟩ => summable_of_sum_le (fun _ => sq_nonneg _) hb, fun hs => ?_⟩
  exact ⟨_, fun s => hs.sum_le_tsum s (fun _ _ => sq_nonneg _)⟩

private theorem pair_law (hG : Measurable G) (he : ∀ w, F w = G (h + w)) :
    (white ι).map F = (shifted h).map G := by
  rw [shifted, Measure.map_map hG (by fun_prop)]
  exact congrArg (Measure.map · (white ι)) (funext he)

theorem transfer (hG : Measurable G) (he : ∀ w, F w = G (h + w)) {B : ℝ}
    (hb : ∀ I : Finset ι, ∑ i ∈ I, h i ^ 2 ≤ B) {A : Set Y} (hA : MeasurableSet A) :
    ((white ι).map F).real A ^ 2 ≤ Real.exp B * ((white ι).map G).real A := by
  rw [pair_law hG he, map_measureReal_apply hG hA, map_measureReal_apply hG hA]
  have hz : shifted (0 : ι → ℝ) = white ι := by simp [shifted, Measure.map_id']
  have hi := stream_bound h 0 (B := B) (by simpa using hb) _ (hG hA)
  rwa [hz] at hi


/-- Reconstructible Gaussian innovations. All the observation dynamics cancel from the
dichotomy. Under a change of launch, the innovation needed to replay the same record
changes by a deterministic array. Its squared length decides both implications. -/
theorem innovation (hG : Measurable G) (hD : Measurable D) (hd : Function.LeftInverse D G)
    (he : ∀ w, F w = G (h + w)) :
    ((white ι).map F ≪ (white ι).map G ↔ Summable (fun i => h i ^ 2)) ∧
    ((white ι).map F ⟂ₘ (white ι).map G ↔ ¬ Summable (fun i => h i ^ 2)) := by
  have hac : BoundedShift h → (white ι).map F ≪ (white ι).map G := by
    rintro ⟨B,hb⟩
    exact dominates fun A hA => transfer hG he hb hA
  have hsing : ¬ BoundedShift h → (white ι).map F ⟂ₘ (white ι).map G := by
    intro hn
    rw [pair_law hG he]
    obtain ⟨s, hs, h₁, h₂⟩ := singular h hn
    have eid : (fun w => D (G w)) = id := hd.comp_eq_id
    refine ⟨D ⁻¹' s, hD hs, ?_, ?_⟩
    · rw [Measure.map_apply hG (hD hs), Set.preimage_preimage, eid, Set.preimage_id]
      exact h₁
    · rw [Measure.map_apply hG (hD hs).compl, Set.preimage_compl,
        Set.preimage_preimage, eid, Set.preimage_id]
      exact h₂

  have hF : Measurable F := (funext he).symm ▸ hG.comp (measurable_const_add h)
  have : IsProbabilityMeasure ((white ι).map F) :=
    inferInstance
  rw [← bounded_iff]
  refine ⟨⟨fun ha => by_contra fun hn => ?_, hac⟩, ⟨fun hs h => ?_, hsing⟩⟩
  · exact (NeZero.ne _) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ha (hsing hn))
  · exact (NeZero.ne _) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular (hac h) hs)

assert_kernel_only bounded_iff
assert_kernel_only transfer
assert_kernel_only innovation

end TetraStereo.Engine.RingSaddle.GaussianBound
end
