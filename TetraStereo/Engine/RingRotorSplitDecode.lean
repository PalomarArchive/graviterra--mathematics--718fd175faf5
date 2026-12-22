module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorExposure
public import TetraStereo.Engine.RingRotorStreamAmplitude

@[expose] public section

/-!
# A universal observable of the launch and a simultaneous decoder
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound
namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι)

/-- No velocity at the instant of launch is observed. These are selected position
coordinates immediately before the first thermostat. -/
def kept (i : {i // S.visible i}) : ℝ := x.1 i + S.a 0 * S.speed 0 x i

lemma delta_eq (i : {i // S.visible i}) :
    S.delta x y i = S.kept x i - S.kept y i := by
  unfold kept delta
  ring

theorem kept_iff [Finite ι] (hm : S.Regular) :
    (S.law x ≪ S.law y ↔ S.kept x = S.kept y) ∧
    (S.law x ⟂ₘ S.law y ↔ S.kept x ≠ S.kept y) := by
  have e : S.law x ≪ S.law y ↔ S.kept x = S.kept y := by
    rw [(S.classification x y hm).1]
    refine ⟨fun h => funext fun i => sub_eq_zero.mp ?_, fun h i hi => ?_⟩
    · rw [← S.delta_eq]
      exact h i i.2
    · rw [S.delta_eq x y ⟨i,hi⟩,h,sub_self]
  refine ⟨e,?_⟩
  rw [ne_eq, ← e, (S.dichotomy x y hm).1, (S.dichotomy x y hm).2]

private lemma one (hm : S.Regular) (i : {i // S.visible i}) :
    ∃ D : (ℕ → ι → ℝ) → ℝ, Measurable D ∧
      ∀ᵐ w ∂white (ι × ℕ), ∀ u, D (S.positions u w) = S.kept u i := by
  let j := fun n : ℕ => (i.1,n+1)

  have hj : Function.Injective j := by
    intro k n e
    exact Nat.succ.inj (congrArg Prod.snd e)
  obtain ⟨L,hL,ha⟩ := amplitude j (S.exposure i) hj i.2
  let r : Phase ι := 0
  refine ⟨fun q => S.kept r i - S.b 0 * L (S.read r q),
    measurable_const.sub (measurable_const.mul (hL.comp (S.measurable_read r hm))), ?_⟩
  filter_upwards [ha] with w hw
  intro u
  rw [S.replay u r w, S.recover r (S.shift u r + w)]
  rw [hw (-(S.delta u r i / S.b 0)) _ fun k => by
    simp only [Pi.add_apply, j, S.shift_tail], S.delta_eq u r i]
  have hb := S.hb 0
  field_simp
  ring

/-- One measurable decoder and a single exceptional set of bath sequences,
valid simultaneously for all launches, including launches chosen after seeing the bath. -/
theorem universal_decoder [Countable ι] (hm : S.Regular) :
    ∃ D : (ℕ → ι → ℝ) → ({i // S.visible i} → ℝ), Measurable D ∧
      ∀ᵐ w ∂white (ι × ℕ), ∀ u, D (S.positions u w) = S.kept u := by
  choose f hf ha using S.one hm
  refine ⟨fun q i => f i q, Measurable.of_eval hf, ?_⟩
  filter_upwards [ae_all_iff.mpr ha] with w hw
  exact fun u => funext fun i => hw i u

assert_kernel_only delta_eq
assert_kernel_only kept_iff
assert_kernel_only universal_decoder

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
