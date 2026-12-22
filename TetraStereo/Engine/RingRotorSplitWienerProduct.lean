module

public import TetraStereo.Engine.RingRotorSplitClock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

@[expose] public section

/-!
# Euler's sine product at an imaginary argument and one range of the clock

The dummy mode at zero contributes a factor of one. The remaining modes
are indexed by positive integers. This convention is crucial to match the
real hyperbolic product with the rates used by the clock theorem.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Clock

/-- The hyperbolic factor with its continuous value at zero. -/
def rangeFactor (k x : ℝ) := if k*x = 0 then (1:ℝ) else k*x / sinh (k*x)

@[simp] theorem rangeFactor_zero (k : ℝ) : rangeFactor k 0 = 1 := by
  simp [rangeFactor]

theorem rangeFactor_of_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    rangeFactor k x = k*x / sinh (k*x) :=
  ite_eq_right (mul_pos hk hx).ne'

theorem euler_sinh (t : ℝ) :
    Tendsto (fun n : ℕ => t * ∏ j ∈ Finset.range n,
      (1 + (t/π)^2 / ((j:ℝ)+1)^2)) atTop (𝓝 (sinh t)) := by
  let z := ((t/π : ℝ) : ℂ) * Complex.I
  have hx : (π:ℂ) * z = (t:ℂ) * Complex.I := by
    unfold z
    rw [← mul_assoc,← Complex.ofReal_mul,
      mul_div_cancel₀ _ Real.pi_ne_zero]
  have hp (n : ℕ) : (∏ j ∈ Finset.range n, ((1:ℂ) - z^2 / ((j:ℂ)+1)^2)) =
      ((∏ j ∈ Finset.range n, (1 + (t/π)^2 / ((j:ℝ)+1)^2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    unfold z
    rw [mul_pow,Complex.I_sq,mul_neg_one,neg_div,sub_neg_eq_add]
    norm_cast
  convert (Complex.continuous_im.tendsto _).comp (Complex.tendsto_euler_sin_prod z) using 1
  · ext n
    rw [Function.comp_apply,hx,hp,mul_right_comm,← Complex.ofReal_mul,
      Complex.mul_I_im,Complex.ofReal_re]
  · rw [hx,Complex.sin_mul_I,← Complex.ofReal_sinh,Complex.mul_I_im,Complex.ofReal_re]

def rangeModes (x : ℝ) (n : ℕ) := x^2 * unitMode n

theorem rangeModes_pos (x : ℝ) (n : ℕ) : 0 ≤ rangeModes x n :=
  mul_nonneg (sq_nonneg x) (unit_pos n)

theorem rangeModes_sum (x : ℝ) : Summable (rangeModes x) :=
  unit_sum.summable.mul_left _

theorem sinh_exponent {s : ℝ} (hs : 0 < s) (x : ℝ) :
    sinh (√(2*s)*x) = (√(2*s)*x) * exp (exponent (rangeModes x) s) := by
  let f := fun n => log (1+s*rangeModes x n)
  have hf : HasSum f (exponent (rangeModes x) s) :=
    (log_sum (rangeModes_pos x) (rangeModes_sum x) hs).hasSum
  rw [← hasSum_nat_add_iff' 1] at hf
  have hz : f 0 = 0 := by simp [f,rangeModes,unitMode]
  simp only [Finset.range_one,Finset.sum_singleton,hz,sub_zero] at hf
  apply tendsto_nhds_unique (euler_sinh _)
  apply (hf.rexp.tendsto_prod_nat.const_mul (√(2*s)*x)).congr
  intro n
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hn := rangeModes_pos x (j+1)
  rw [Function.comp_apply]
  unfold f
  rw [exp_log (by positivity)]
  unfold rangeModes unitMode
  rw [Nat.cast_add,Nat.cast_one,div_pow,mul_pow,sq_sqrt (by positivity)]
  ring

theorem rangeFactor_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    rangeFactor (√(2*s)) x = lap (rangeModes x) s := by
  by_cases hx : √(2*s)*x = 0
  · have h : x = 0 := (mul_eq_zero.mp hx).resolve_left (by positivity)
    simp [h,lap,exponent,rangeModes]
  rw [rangeFactor,ite_eq_right hx,sinh_exponent hs,lap,exp_neg,
    ← one_div,div_mul_eq_div_div,div_self hx]

assert_kernel_only rangeFactor_eq
end TetraStereo.Engine.RingSaddle.Clock
