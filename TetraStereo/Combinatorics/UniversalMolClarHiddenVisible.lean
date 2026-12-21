module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenRootRate

@[expose] public section

/-! # A single-copy test attaining the sharp variation exponent -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

private theorem scale_sq {x y : ℂ} {a : ℝ} (s : 0 < a)
    (h : Complex.normSq x = a * Complex.normSq y) :
    |(conj x*y).re|^2 + (conj x*y).im^2 = (Real.sqrt a * Complex.normSq y)^2 := by
  rw [sq_abs,mul_pow,Real.sq_sqrt s.le,sq (Complex.normSq y),←mul_assoc,←h,
    ←Complex.normSq_conj x,←Complex.normSq_mul,Complex.normSq_apply,sq,sq]

private theorem phase_bound {x y : ℂ} {a : ℝ} (s : 0 < a)
    (h : Complex.normSq x = a * Complex.normSq y) :
    Real.sqrt a * (Complex.normSq y + (swing x y).re) ≤ 2 * |(conj x*y).re| := by
  by_cases t : y = 0
  · simp [t,swing]
  have q : 0 < Complex.normSq y := by rw [Complex.normSq_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr t) _
  have w : |(conj x*y).re| ≤ Real.sqrt a * Complex.normSq y :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (scale_sq s h))
      (by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < Real.sqrt a * Complex.normSq y by positivity)).mp
  have m := swing_plus x y
  rw [h,←sq_abs] at m
  rw [show Real.sqrt a * Complex.normSq y * (Real.sqrt a * (Complex.normSq y + (swing x y).re)) =
        Real.sqrt a ^ 2 * Complex.normSq y * (Complex.normSq y + (swing x y).re) by ring,
      Real.sq_sqrt s.le]
  linarith only [m,mul_le_mul_of_nonneg_right w (abs_nonneg (conj x*y).re)]

omit [Fintype J] in
theorem Layout.tv_sum (F : Sites I → Bool → Bra) :
    variation (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) =
      ∑ z, |(l.signalAt F z).re| := by
  rw [seen_row,seen_row,variation]
  simp only [table,l.interference,phase,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,←sub_eq_add_neg,Nat.cast_ofNat,visibility,Layout.signalAt]

theorem Layout.visible_rate (f : ∀ i, Frame (F i)) (h : l.hinges r F) :
    rate (paletteMode r)^n ≤
      2 * variation (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) := by
  rw [l.tv_sum,mul_sum,←l.sqrt_mass f h]
  have s := le_add_of_nonneg_right (a := ∑ z, Real.sqrt (ratioWord r (l.tag r z)) *
    table F (l.branch true) z) (l.sqrt_phase f h)
  rw [←sum_add_distrib] at s
  apply s.trans
  refine sum_le_sum fun z _ => ?_
  rw [←mul_add]
  exact phase_bound (ratioWord_pos _ _) (l.labeled h z)

theorem Layout.binary_rate (f : ∀ i, Frame (F i)) (h : l.hinges true F) :
    variation (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) =
      rate .binary ^ n := by
  rw [l.tv_sum,show Mode.binary = paletteMode true from rfl,←l.sqrt_mass f h]
  refine sum_congr rfl fun z _ => ?_
  have e : |(l.signalAt F z).re|^2 + (l.signalAt F z).im^2 =
      (Real.sqrt (ratioWord true (l.tag true z)) * table F (l.branch true) z)^2 :=
    scale_sq (ratioWord_pos _ _) (l.labeled h z)
  rw [l.real_signal h,zero_pow (by decide : 2 ≠ 0),add_zero] at e
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    ((l.branch_probability f true).1 z))).mp e

assert_kernel_only Layout.visible_rate
assert_kernel_only Layout.binary_rate

end
end TetraStereo.Clar.Hidden
