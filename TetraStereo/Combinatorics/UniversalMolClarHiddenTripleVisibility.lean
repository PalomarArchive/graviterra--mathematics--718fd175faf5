module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleBalance

@[expose] public section

/-! # A constant one-copy advantage from three rounds on all sextets -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n m : ℕ} (l : Layout I J n) {q : Scheme Site (m+1)} {c : ℝ}

theorem matched_visibility {x y : ℂ} (h : Complex.normSq x = Complex.normSq y) :
    Complex.normSq y + (swing x y).re ≤ 2 * |(conj x*y).re| := by
  by_cases t : x = 0
  · simp [←h,t,swing]
  have p : 0 < Complex.normSq x := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr t) _
  have n : ‖x‖ = ‖y‖ := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have d : |(conj x*y).re| ≤ Complex.normSq x := by
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,Complex.norm_conj,←n,Complex.normSq_eq_norm_sq,sq]
  apply (mul_le_mul_iff_right₀ p).mp
  rw [swing_plus,←sq_abs]
  linarith only [mul_le_mul_of_nonneg_left d (abs_nonneg (conj x*y).re)]

theorem Layout.simultaneous_visibility (h : PhaseData q c) :
    (1+c^n)/2 ≤ variation (schemeTable (l.simultaneous q) (l.cat false))
      (schemeTable (l.simultaneous q) (l.cat true)) := by
  have u := congrArg Complex.re (l.traced_signal h)
  rw [Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] at u
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),←l.traced_total h,←u,←sum_add_distrib,
    variation,mul_comm,mul_sum]
  refine sum_le_sum fun z _ => ?_
  simp only [schemeTable,table,l.interference,phase,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,←sub_eq_add_neg,Nat.cast_ofNat,visibility]
  exact matched_visibility (l.traced_equal h z)

theorem Layout.triple_visibility :
    (1+(3/5:ℝ)^n)/2 ≤
      variation (schemeTable (l.simultaneous Triple.readout) (l.cat false))
        (schemeTable (l.simultaneous Triple.readout) (l.cat true)) :=
  l.simultaneous_visibility third_data

assert_kernel_only matched_visibility
assert_kernel_only Layout.simultaneous_visibility
assert_kernel_only Layout.triple_visibility

end
end TetraStereo.Clar.Hidden
