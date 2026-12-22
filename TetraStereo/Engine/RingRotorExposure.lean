module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorSplitLaw
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Which launch coordinates do the laws retain?
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound
namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι)

/-- The deterministic exposure is indexed starting with the second recorded position. -/
def exposure (i : ι) (n : ℕ) : ℝ :=
  ((S.a (n+1) / S.b (n+1) + S.decay i (n+1)) / S.noise i (n+1)) *
    ∏ k ∈ Finset.range n, -(S.a (k+1) / S.b (k+1))

def visible (i : ι) : Prop := ¬ Summable fun n => S.exposure i n ^ 2

theorem gap_product (i : ι) (n : ℕ) :
    S.gap x y i (n+1) =
      (∏ k ∈ Finset.range n, -(S.a (k+1) / S.b (k+1))) * (-(S.delta x y i / S.b 0)) := by
  induction n with
  | zero => simp [gap]
  | succ n ih =>
    rw [gap,ih,Finset.prod_range_succ]
    ring

theorem shift_tail (i : ι) (n : ℕ) :
    S.shift x y (i,n+1) = S.exposure i n * (-(S.delta x y i / S.b 0)) := by
  simp only [shift, exposure]
  rw [gap, gap_product]
  ring


theorem signature [Finite ι] :
    Summable (fun t => S.shift x y t ^ 2) ↔ ∀ i, S.visible i → S.delta x y i = 0 := by
  let := Fintype.ofFinite ι
  rw [summable_prod_of_nonneg (fun _ => sq_nonneg _), and_iff_left ((hasSum_fintype _).summable)]
  apply forall_congr'
  intro i
  rw [← summable_nat_add_iff 1]
  simp only [shift_tail, mul_pow]
  by_cases h : S.delta x y i = 0
  · simp [h]
  have hn := pow_ne_zero 2 (neg_ne_zero.mpr (div_ne_zero h (S.hb 0)))
  rw [summable_mul_right_iff hn]
  simp [visible,h]

/-- The positions may be coupled nonlinearly. In the launch coordinate just before
the first thermostat, the answer separates exactly by bath channel. -/
theorem classification [Finite ι] (hm : S.Regular) :
    (S.law x ≪ S.law y ↔ ∀ i, S.visible i → S.delta x y i = 0) ∧
    (S.law x ⟂ₘ S.law y ↔ ∃ i, S.visible i ∧ S.delta x y i ≠ 0) := by
  rw [(S.dichotomy x y hm).1, (S.dichotomy x y hm).2, signature]
  simp [not_forall]

assert_kernel_only gap_product
assert_kernel_only shift_tail
assert_kernel_only signature
assert_kernel_only classification

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
