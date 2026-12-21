module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenQuadratic

@[expose] public section

/-! # Attaining the binomial overlap within a universal constant -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

private theorem lower {x y : ℂ} {a : ℝ} (p : 0 < a)
    (h : Complex.normSq x = a * Complex.normSq y) :
    min a 1 * (Complex.normSq y + (swing x y).re) ≤ 2 * pairLoss x y := by
  by_cases t : y = 0
  · simp [t,swing,pairLoss]
  have q : 0 < Complex.normSq y := by rw [Complex.normSq_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr t) _
  have u := h.trans_gt (mul_pos p q)
  have m : min a 1 * (Complex.normSq x + Complex.normSq y) ≤ 2 * Complex.normSq x := by
    linarith only [h,mul_le_mul_of_nonneg_right (min_le_right a 1) u.le,
      mul_le_mul_of_nonneg_right (min_le_left a 1) q.le]
  have z : 0 ≤ Complex.normSq y + (swing x y).re := by
    apply (mul_le_mul_iff_right₀ u).mp
    rw [mul_zero,swing_plus]
    positivity
  apply (mul_le_mul_iff_right₀ (add_pos u q)).mp
  have v := mul_le_mul_of_nonneg_right m z
  rw [mul_assoc (2:ℝ),swing_plus] at v
  linarith only [v,pair_quadratic x y,sq_nonneg (pairLoss x y)]

theorem Layout.efficiency (f : ∀ i, Frame (F i)) (h : l.hinges r F) :
    branchMass r n ≤ 2 * rootLoss (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) := by
  rw [l.loss_sum,mul_sum,←l.likelihood f h]
  have s := le_add_of_nonneg_right (a := ∑ z, attenuation r (l.tag r z) *
    table F (l.branch true) z) (l.retained f h)
  rw [←sum_add_distrib] at s
  apply s.trans
  refine sum_le_sum fun z _ => ?_
  rw [←mul_add]
  exact lower (ratioWord_pos _ _) (l.labeled h z)

theorem Layout.real_signal (h : l.hinges true F) (z : Bits I) : (l.signalAt F z).im = 0 := by
  have d (w) := l.factor (gauge F) z w
  simp only [gauge_gauge] at d
  rw [Layout.signalAt,d,d,map_mul,map_prod,mul_mul_mul_comm,←prod_mul_distrib]
  apply Complex.conj_eq_iff_im.mp
  rw [map_mul,map_prod]
  congr 1
  · exact prod_congr rfl fun k _ => Complex.conj_eq_iff_im.mpr
      (straight_second (real_straight ((h k).real rfl) ((l.groups z).1 k)))
  rw [map_mul,starRingEnd_self_apply,mul_comm]

theorem Layout.exact_binary (f : ∀ i, Frame (F i)) (h : l.hinges true F) :
    rootLoss (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) =
      2 * branchMass true n := by
  rw [l.loss_sum,←l.likelihood f h,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have m := l.real_signal h z
  rw [pair_real m]
  change 2 * min (table F (l.branch false) z) (table F (l.branch true) z) = _
  rw [l.labeled h,attenuation,min_mul_of_nonneg _ _ ((l.branch_probability f true).1 z),one_mul]

assert_kernel_only Layout.efficiency
assert_kernel_only Layout.exact_binary

end
end TetraStereo.Clar.Hidden
