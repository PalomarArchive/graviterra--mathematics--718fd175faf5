module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenImpulse

@[expose] public section

/-! # Conjugate-square phases retain a real component under averaging -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

/-- The second-harmonic phase of the interference, weighted by the second law. -/
def swing (x y : ℂ) := (conj x * y)^2 / (Complex.normSq x : ℂ)

theorem swing_mul (x y u v : ℂ) : swing (x*u) (y*v) = swing x y * swing u v := by
  rw [swing,swing,swing,map_mul,mul_mul_mul_comm,mul_pow,Complex.normSq_mul,
    Complex.ofReal_mul,div_mul_div_comm]

theorem swing_self (x : ℂ) : swing x x = (Complex.normSq x : ℂ) := by
  by_cases a : x = 0
  · simp [a,swing]
  rw [swing,←Complex.normSq_eq_conj_mul_self,sq,mul_div_cancel_right₀]
  simp [Complex.normSq_eq_norm_sq,a]

theorem swing_prod {K : Type*} (S : Finset K) (x y : K → ℂ) :
    swing (∏ i ∈ S, x i) (∏ i ∈ S, y i) = ∏ i ∈ S, swing (x i) (y i) := by
  induction S using Finset.induction with
  | empty => simp [swing]
  | @insert i S h ih => simp only [prod_insert h,swing_mul,ih]

theorem swing_eq (x y : ℂ) :
    (Complex.normSq x : ℂ) * swing x y = (conj x * y)^2 := by
  by_cases a : x = 0
  · simp [a]
  rw [swing,mul_div_cancel₀]
  simp [Complex.normSq_eq_norm_sq,a]

theorem swing_parts (x y : ℂ) :
    Complex.normSq x * (swing x y).re = (conj x*y).re^2 - (conj x*y).im^2 ∧
    Complex.normSq x * (swing x y).im = 2*(conj x*y).re*(conj x*y).im := by
  have u := congrArg Complex.re (swing_eq x y)
  have v := congrArg Complex.im (swing_eq x y)
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] at u v
  constructor
  · simpa only [sq,Complex.mul_re,Complex.mul_im] using u
  simp only [Complex.mul_re,Complex.mul_im]
  linarith only [v]

theorem swing_plus (x y : ℂ) :
    Complex.normSq x * (Complex.normSq y + (swing x y).re) = 2*(conj x*y).re^2 := by
  have u : Complex.normSq x * Complex.normSq y = (conj x*y).re^2 + (conj x*y).im^2 := by
    rw [←Complex.normSq_conj x,←Complex.normSq_mul,Complex.normSq_apply,sq,sq]
  rw [mul_add,u,(swing_parts x y).1]
  ring

theorem swing_real (x y : ℂ) (e : (conj x*y).im = 0) :
    0 ≤ (swing x y).re ∧ (swing x y).im = 0 := by
  by_cases h : x = 0
  · simp [swing,h]
  have p : 0 < Complex.normSq x := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr h) _
  have d := swing_parts x y
  rw [e,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero] at d
  constructor
  · apply (mul_le_mul_iff_right₀ p).mp
    rw [mul_zero,d.1]
    exact sq_nonneg _
  exact (mul_eq_zero.mp d.2).resolve_left p.ne'

assert_kernel_only swing_plus
assert_kernel_only swing_real

end
end TetraStereo.Clar.Hidden
