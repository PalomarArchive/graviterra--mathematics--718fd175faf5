module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleLight

@[expose] public section

/-! # Equal branch probabilities and the exact squared real phase -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem scale_norm (b) : Complex.normSq (scale b) = (den b)⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,scale_real,scale_sq]

theorem norm_sum (x y : ℂ) :
    Complex.normSq (x+y) = Complex.normSq x + Complex.normSq y + 2*(conj x*y).re := by
  simp [Complex.normSq_apply]
  ring

theorem norm_diff (x y : ℂ) :
    Complex.normSq (x-y) = Complex.normSq x + Complex.normSq y - 2*(conj x*y).re := by
  simpa only [sub_eq_add_neg,neg_mul,mul_neg,Complex.normSq_neg,Complex.neg_re] using
    norm_sum x (-y)

theorem mixing (x y : ℂ) :
    (conj (scale false * (x+y)) * (scale true * (x-y))).re^2 =
      (Complex.normSq x - Complex.normSq y)^2 / 240 := by
  have t : (scale false * scale true).re^2 = 1/240 := by
    have e := congrArg Complex.re (show
        (scale false * scale true) * (scale false * scale true) =
          (((den false)⁻¹ * (den true)⁻¹ : ℝ) : ℂ) by
            rw [mul_mul_mul_comm,scale_sq,scale_sq,Complex.ofReal_mul])
    norm_num [scale,den,Complex.mul_re,Complex.mul_im] at e ⊢
    linarith
  have a : (conj (x+y) * (x-y)).re = Complex.normSq x - Complex.normSq y := by
    simp [Complex.normSq_apply]; ring
  have b : (scale false * scale true).im = 0 := by simp [scale]
  rw [map_mul,scale_real,mul_mul_mul_comm,Complex.mul_re,b,zero_mul,sub_zero,a,mul_pow,t]
  ring

theorem Prefix.prob (p : Prefix) (r t b) : Complex.normSq (p.amp r t b) = p.P r := by
  cases b <;> simp only [amp,Bool.false_eq_true,↓reduceIte,Complex.normSq_mul,scale_norm,
    den,norm_sum,norm_diff,p.weight,p.AB] <;> ring

theorem Prefix.real_sq (p : Prefix) (r t) :
    (conj (p.amp r t false) * p.amp r t true).re ^ 2 = p.P r ^ 2 * ((16-8*p.u^2)/15) := by
  simp only [amp,↓reduceIte,Bool.false_eq_true,mixing,p.spread]
  ring

assert_kernel_only Prefix.prob
assert_kernel_only Prefix.real_sq

end
end TetraStereo.Clar.Affinity.Triple
