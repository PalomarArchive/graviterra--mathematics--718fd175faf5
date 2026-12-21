module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleSwing

@[expose] public section

/-! # The three-round local phase coefficient is exactly three fifths -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section

theorem four_sum (i j k : Bool) :
    (∑ l, ∑ r, ∑ t, swing ((Triple.Prefix.mk i j k l).amp r t false)
      ((Triple.Prefix.mk i j k l).amp r t true)) = (3/40:ℂ) := by
  have p := (split_ortho (zAxis i) (xAxis j)).sum_sq (zAxis i)
  rw [zOrtho.unit] at p
  simp only [late_sum,←Complex.ofReal_sum,←sum_div,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_bool,nsmul_eq_mul,←mul_sum]
  change ((((((2:ℕ) : ℝ) * 17 - 16 * (∑ l, pair (zAxis i) (split (zAxis i) (xAxis j) l)^2)) /
    240 : ℝ) : ℂ)) = _
  rw [p]
  norm_num

theorem triple_signal :
    (∑ z, swing (Triple.amp false z) (Triple.amp true z)) = (3/5:ℂ) := by
  rw [layers]
  simp only [amp_leaf,four_sum,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
  norm_num

assert_kernel_only triple_signal

end
end TetraStereo.Clar.Hidden
