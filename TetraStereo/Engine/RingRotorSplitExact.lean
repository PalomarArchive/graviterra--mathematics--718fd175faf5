module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorSplitDecode

@[expose] public section

/-!
# Exactly what a single infinite post-launch record can reveal
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound
namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι)

lemma measurable_kept (hm : S.Regular) : Measurable S.kept := by
  have h := hm.1 0
  refine Measurable.of_eval fun i => ?_
  unfold kept speed
  fun_prop

/-- Realize any visible tuple by setting the other positions to zero and cancelling
the pre-thermostat velocity by the choice of the launch velocity. -/
def source (z : {i // S.visible i} → ℝ) : Phase ι := by
  classical
  let q := fun i => if hi : S.visible i then z ⟨i,hi⟩ else 0
  exact (q, fun i => -(S.before 0 q i))

lemma measurable_source (hm : S.Regular) : Measurable S.source := by
  classical
  let q := fun (z : {i // S.visible i} → ℝ) i => if hi : S.visible i then z ⟨i,hi⟩ else 0
  have hq : Measurable q := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : S.visible i
    · simpa only [q, dite_eq_left hi] using measurable_pi_apply (X := fun _ => ℝ) (⟨i,hi⟩ : {i // S.visible i})
    · simp only [q,dite_eq_right hi]
      exact measurable_const
  exact hq.prodMk ((hm.1 0).comp hq).neg

theorem kept_source : Function.RightInverse S.source S.kept := by
  intro z
  ext i
  simp [kept,speed,source,i.2]


theorem on_records [Countable ι] (hm : S.Regular) :
    ∃ D : (ℕ → ι → ℝ) → ({i // S.visible i} → ℝ), Measurable D ∧
      ∀ u, ∀ᵐ q ∂S.law u, D q = S.kept u := by
  obtain ⟨D,hD,h⟩ := S.universal_decoder hm
  refine ⟨D,hD,fun u => ?_⟩
  exact (ae_map_iff (S.measurable_positions u hm).aemeasurable
    (measurableSet_eq_fun hD measurable_const)).mpr (h.mono fun _ hw => hw u)

variable {Y : Type*} [MeasurableSpace Y] {f : Phase ι → Y}

/-- Every measurable question with a zero-error answer on one record is
exactly a measurable function of the visible pre-thermostat coordinates. -/
theorem recoverable_iff [Finite ι] (hm : S.Regular) (hf : Measurable f) :
    (∃ D : (ℕ → ι → ℝ) → Y, Measurable D ∧ ∀ u, ∀ᵐ q ∂S.law u, D q = f u) ↔
      ∀ u v, S.kept u = S.kept v → f u = f v := by
  constructor
  · rintro ⟨D,_,h⟩ u v he
    have : IsProbabilityMeasure (S.law u) :=
      by unfold law; infer_instance
    have hv := (h v).filter_mono (((S.kept_iff u v hm).1.mpr he).ae_le)
    obtain ⟨_,ha,hb⟩ := ((h u).and hv).exists
    exact ha.symm.trans hb

  · intro h
    obtain ⟨D,hD,hd⟩ := S.on_records hm
    refine ⟨f ∘ S.source ∘ D, hf.comp ((S.measurable_source hm).comp hD), fun u => ?_⟩
    filter_upwards [hd u] with q hq
    simp only [Function.comp_apply,hq]
    exact h _ _ (S.kept_source _)

assert_kernel_only measurable_kept
assert_kernel_only measurable_source
assert_kernel_only kept_source
assert_kernel_only on_records
assert_kernel_only recoverable_iff

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
