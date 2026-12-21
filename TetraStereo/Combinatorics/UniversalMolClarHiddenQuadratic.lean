module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTag

@[expose] public section

/-! # A scalar relation between loss and the squared interference -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

private theorem loss_identity {p q : ℝ} (u : 0 ≤ p) (v : 0 ≤ q) :
    let d := (Real.sqrt p - Real.sqrt q)^2
    d * (2*(p+q)-d) = (p-q)^2 := by
  have e : 2*(p+q) - (Real.sqrt p - Real.sqrt q)^2 = (Real.sqrt p + Real.sqrt q)^2 := by
    linarith only [Real.sq_sqrt u,Real.sq_sqrt v]
  dsimp only
  rw [e,←mul_pow,mul_comm _ (Real.sqrt p + _),←sq_sub_sq,Real.sq_sqrt u,Real.sq_sqrt v]

theorem pair_quadratic (x y : ℂ) :
    pairLoss x y * (2*(Complex.normSq x + Complex.normSq y)-pairLoss x y) =
      4 * (conj x*y).re^2 := by
  let p := Complex.normSq (Quantum.Dimer.d * (x+y))
  let q := Complex.normSq (Quantum.Dimer.d * (x-y))
  have d : Complex.normSq Quantum.Dimer.d = 1/2 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Quantum.Dimer.d_real,Quantum.Dimer.d_sq]
    norm_num
  have e : p+q = Complex.normSq x + Complex.normSq y := by
    simp only [p,q,Complex.normSq_mul,d]
    simp [Complex.normSq_apply]
    ring
  rw [←e,pairLoss,loss_identity (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
  have j := visibility x y
  change |p-q| / 2 = |(conj x*y).re| at j
  rw [←sq_abs (p-q),←sq_abs (conj x*y).re,←j]
  ring

theorem pair_real {x y : ℂ} (h : (conj x*y).im = 0) :
    pairLoss x y = 2 * min (Complex.normSq x) (Complex.normSq y) := by
  have e : (conj x*y).re^2 = Complex.normSq x * Complex.normSq y := by
    rw [←Complex.normSq_conj x,←Complex.normSq_mul,Complex.normSq_apply,h,sq]
    ring
  have q := pair_quadratic x y
  rw [e] at q
  have z : (pairLoss x y - 2 * Complex.normSq x) * (pairLoss x y - 2 * Complex.normSq y) = 0 :=
    by linarith only [q]
  apply le_antisymm (pair_upper x y)
  rcases mul_eq_zero.mp z with a|a
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (sub_eq_zero.mp a).symm
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (sub_eq_zero.mp a).symm

assert_kernel_only pair_quadratic
assert_kernel_only pair_real

end
end TetraStereo.Clar.Hidden
