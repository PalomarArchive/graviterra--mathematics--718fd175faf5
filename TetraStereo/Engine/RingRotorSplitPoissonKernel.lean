module

public import TetraStereo.Engine.RingRotorSplitSwitch
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# The two weighted sign equations

Suppose A = u + exp(−kx) v and D = u + exp(kx) v have derivatives
−k u and k u in the integrated sense below. The sum A + D is constant.
A second conserved quantity is exp(kx) A + exp(−kx) D. The two
conservation laws diagonalize the discounted endpoint kernel. There
is no continuity or differentiability hypothesis on either component.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener

private theorem kernel_exp (x : ℝ) : exp x * exp (-x) = 1 := by
  rw [← exp_add,add_neg_cancel,exp_zero]

private theorem kernel_even (x y z : ℝ) :
    exp x * (y + exp (-x)*z) + exp (-x) * (y + exp x*z) =
      2 * (cosh x * y + z) := by
  rw [cosh_eq,mul_add,← mul_assoc,kernel_exp,one_mul,mul_add (exp (-x)),
    ← mul_assoc,mul_comm (exp (-x)) (exp x),kernel_exp]
  ring

private theorem kernel_odd (x y z : ℝ) :
    exp x * (y + exp (-x)*z) - exp (-x) * (y + exp x*z) =
      y * (exp x - exp (-x)) := by
  rw [mul_add,← mul_assoc,kernel_exp,one_mul,mul_add (exp (-x)),
    ← mul_assoc,mul_comm (exp (-x)) (exp x),kernel_exp]
  ring

private theorem kernel_cos (x : ℝ) : cosh x + 1 = 2 * cosh (x/2)^2 := by
  have he := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  linarith only [he,cosh_sq_sub_sinh_sq (x/2)]

private theorem kernel_sin (x : ℝ) : cosh x - 1 = 2 * sinh (x/2)^2 := by
  have he := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  linarith only [he,cosh_sq_sub_sinh_sq (x/2)]

private theorem split_kernel {a b p q r s : ℝ} (hb : 0 < b)
    (h₁ : cosh b * p + q = cosh a * r + s)
    (h₂ : p + cosh b * q = r + cosh a * s) :
    p + q = (cosh (a/2) / cosh (b/2))^2 * (r + s) ∧
    p - q = (sinh (a/2) / sinh (b/2))^2 * (r - s) := by
  constructor
  · rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 (cosh_pos _).ne')]
    linear_combination (h₁ + h₂ - (p+q) * kernel_cos b + (r+s) * kernel_cos a) / 2
  · rw [div_pow,div_mul_eq_mul_div,eq_div_iff
      (pow_ne_zero 2 (sinh_pos_iff.mpr (half_pos hb)).ne')]
    linear_combination (h₁ - h₂ - (p-q) * kernel_sin b + (r-s) * kernel_sin a) / 2

theorem weighted_kernel {u v : ℝ → ℝ} {c d k : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hk : 0 < k) (hi : IntervalIntegrable u volume c d)
    (hp : ∀ x ∈ Set.Icc c d, u x + exp (-(k*x))*v x =
      u c + exp (-(k*c))*v c - k * ∫ z in c..x, u z)
    (hn : ∀ x ∈ Set.Icc c d, u x + exp (k*x)*v x =
      u c + exp (k*c)*v c + k * ∫ z in c..x, u z) :
    u d + v d = (cosh (k*c/2) / cosh (k*d/2))^2 * (u c + v c) ∧
    u d - v d = (sinh (k*c/2) / sinh (k*d/2))^2 * (u c - v c) := by
  let F := fun x => ∫ z in c..x, u z
  let A := fun x => u c + exp (-(k*c))*v c - k * F x
  let D := fun x => u c + exp (k*c)*v c + k * F x
  let G := fun x => exp (k*x) * A x + exp (-(k*x)) * D x
  have hF : ContinuousOn F (Icc c d) := by
    rw [← uIcc_of_le hcd]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hA : ContinuousOn A (Icc c d) := continuousOn_const.sub (continuousOn_const.mul hF)
  have hD : ContinuousOn D (Icc c d) := continuousOn_const.add (continuousOn_const.mul hF)
  have h₁ : ContinuousOn (fun x : ℝ => exp (k*x)) (Icc c d) := by fun_prop
  have h₂ : ContinuousOn (fun x : ℝ => exp (-(k*x))) (Icc c d) := by fun_prop
  have he (x : ℝ) (hx : x ∈ Icc c d) :
      exp (k*x) * A x - exp (-(k*x)) * D x = u x * (exp (k*x) - exp (-(k*x))) := by
    dsimp only [A,D,F]
    rw [← hp x hx,← hn x hx]
    exact kernel_odd _ _ _
  have hpos (x : ℝ) (hx : x ∈ Icc c d) : exp (k*x) - exp (-(k*x)) ≠ 0 :=
    (sub_pos.mpr (exp_lt_exp.mpr (neg_lt_self (mul_pos hk (hc.trans_le hx.1))))).ne'
  have hu : ContinuousOn u (Icc c d) := by
    refine (((h₁.mul hA).sub (h₂.mul hD)).div (h₁.sub h₂) hpos).congr ?_
    intro x hx
    exact (eq_div_iff (hpos x hx)).mpr (he x hx).symm
  have hg : ∫ _x in c..d, (0:ℝ) = G d - G c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G)
      hcd ((h₁.mul hA).add (h₂.mul hD)) ?_ intervalIntegrable_const
    intro x hx
    have hm := Icc_mem_nhds hx.1 hx.2
    have h₃ : HasDerivAt F (u x) x := by
      refine intervalIntegral.integral_hasDerivAt_right
        (hi.mono_set ?_) ?_ (hu.continuousAt hm)
      · rw [uIcc_of_le hx.1.le,uIcc_of_le hcd]
        exact Icc_subset_Icc le_rfl hx.2.le
      · exact ⟨_,hm,hu.aestronglyMeasurable measurableSet_Icc⟩
    have ha : HasDerivAt A (-(k * u x)) x := (h₃.const_mul k).const_sub _
    have hd : HasDerivAt D (k * u x) x := (h₃.const_mul k).const_add _
    have hl := (hasDerivAt_id' x).const_mul k
    convert (hl.exp.mul ha).add (hl.neg.exp.mul hd) using 1
    linear_combination -k * he x ⟨hx.1.le,hx.2.le⟩
  have hG (x : ℝ) (hx : x ∈ Icc c d) : G x = 2 * (cosh (k*x)*u x + v x) := by
    dsimp only [G,A,D,F]
    rw [← hp x hx,← hn x hx]
    exact kernel_even _ _ _
  have hx : d ∈ Icc c d := ⟨hcd,le_rfl⟩
  apply split_kernel (mul_pos hk (hc.trans_le hcd))
  · rw [intervalIntegral.integral_zero,hG d hx,hG c ⟨le_rfl,hcd⟩] at hg
    linarith only [hg]
  · rw [cosh_eq,cosh_eq]
    linear_combination (hp d hx + hn d hx) / 2

assert_kernel_only weighted_kernel
end TetraStereo.Engine.RingSaddle.Wiener
end
