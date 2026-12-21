module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleTotal
public import TetraStereo.Combinatorics.UniversalMolClarHiddenSwing

@[expose] public section

/-! # A real second-harmonic signal after the conjugate outcomes are paired -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section

theorem prefix_swing (p : Triple.Prefix) (r t) :
    (swing (p.amp r t false) (p.amp r t true)).re =
      p.P r * ((17-16*p.u^2)/15) := by
  by_cases e : p.P r = 0
  · simp [swing,p.prob,e]
  have q := swing_plus (p.amp r t false) (p.amp r t true)
  rw [p.prob,p.prob,p.real_sq] at q
  apply mul_left_cancel₀ e
  linarith only [q]

theorem swing_flip (x y : ℂ) : swing (conj x) (conj y) = conj (swing x y) := by
  simp [swing]

theorem y_sum (p : Triple.Prefix) (r) :
    (∑ t, swing (p.amp r t false) (p.amp r t true)) =
      ((2 * p.P r * ((17-16*p.u^2)/15) : ℝ) : ℂ) := by
  rw [Fintype.sum_bool,p.flip,p.flip,swing_flip]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.conj_re,prefix_swing,Complex.ofReal_re]
    ring
  simp only [Complex.add_im,Complex.conj_im,Complex.ofReal_im,neg_add_cancel]

theorem late_sum (p : Triple.Prefix) :
    (∑ r, ∑ t, swing (p.amp r t false) (p.amp r t true)) =
      (((17-16*p.u^2)/240 : ℝ) : ℂ) := by
  simp only [y_sum,←Complex.ofReal_sum,←sum_mul,←mul_sum,p.P_total]
  congr 1
  ring

assert_kernel_only prefix_swing
assert_kernel_only late_sum

end
end TetraStereo.Clar.Hidden
