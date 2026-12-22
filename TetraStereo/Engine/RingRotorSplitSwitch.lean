module

public import TetraStereo.KernelOnly
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Sign transitions without a strong Markov argument

For the signed range endpoint Y = 2 I − 1, optional sampling on an event
known at c and the pathwise occupation identity give a Volterra equation.
Multiplying its primitive by the level turns it into a constant-derivative
problem. This works for any continuous martingale satisfying the stated
stopping conditions, even when the physical clock is not Brownian.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Switch

theorem volterra {f : ℝ → ℝ} {c d : ℝ} (hc : 0 < c) (hd : c ≤ d)
    (hi : IntervalIntegrable f volume c d)
    (he : ∀ x ∈ Icc c d, x * f x + (∫ z in c..x, f z) = c * f c) :
    d^2 * f d = c^2 * f c := by
  let F := fun x => ∫ z in c..x, f z
  have hF : ContinuousOn F (Icc c d) := by
    rw [← uIcc_of_le hd]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hf : ContinuousOn f (Icc c d) := by
    refine (((continuousOn_const (c := c * f c)).sub hF).div continuousOn_id
      (fun x hx => (hc.trans_le hx.1).ne') |>.congr ?_)
    intro x hx
    change f x = (c * f c - F x) / x
    rw [eq_div_iff (hc.trans_le hx.1).ne']
    dsimp [F]
    linarith [he x hx]
  have hG : ∫ _x in c..d, c * f c = d * F d - c * F c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => x * F x) hd (continuousOn_id.mul hF) ?_ intervalIntegrable_const
    intro x hx
    have hm := Icc_mem_nhds hx.1 hx.2
    have h₁ : HasDerivAt F (f x) x := by
      refine intervalIntegral.integral_hasDerivAt_right
        (hi.mono_set ?_) ?_ (hf.continuousAt hm)
      · rw [uIcc_of_le hx.1.le, uIcc_of_le hd]
        exact Icc_subset_Icc le_rfl hx.2.le
      · exact ⟨_, hm, hf.aestronglyMeasurable measurableSet_Icc⟩
    convert (hasDerivAt_id' x).mul h₁ using 1
    dsimp [F]
    linarith [he x ⟨hx.1.le, hx.2.le⟩]
  simp only [F, intervalIntegral.integral_same, mul_zero, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hG
  linear_combination d * (he d ⟨hd, le_rfl⟩) + hG

assert_kernel_only volterra
end TetraStereo.Engine.RingSaddle.Switch
