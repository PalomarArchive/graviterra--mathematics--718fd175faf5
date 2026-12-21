module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBands

@[expose] public section

/-! # An exact product law for branch affinity on the paired masks -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

private theorem sqrt_rate (r : Bool) :
    (∑ i, Real.sqrt (ratioAt r i) * flipLaw r true i) = rate (paletteMode r) := by
  have a : Real.sqrt 240 * Real.sqrt (3/5) = 12 := by
    apply (sq_eq_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 12)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  apply mul_left_cancel₀ (show Real.sqrt 240 ≠ 0 by positivity)
  rw [Fintype.sum_bool,mul_add,←mul_assoc,←mul_assoc]
  cases r with
  | false =>
    have c : Real.sqrt 240 * Real.sqrt (39/25) = (12/5)*Real.sqrt 65 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      norm_num
    change Real.sqrt 240 * Real.sqrt (39/25) * (5/12) +
      Real.sqrt 240 * Real.sqrt (3/5) * (1-5/12) = Real.sqrt 240 * xyzBase
    rw [a,c,xyzBase,mul_div_cancel₀ _ (by positivity)]
    ring
  | true =>
    have c : Real.sqrt 240 * Real.sqrt (27/5) = 36 := by
      apply (sq_eq_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 36)).mp
      rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
      norm_num
    change Real.sqrt 240 * Real.sqrt (27/5) * (1/12) +
      Real.sqrt 240 * Real.sqrt (3/5) * (1-1/12) = Real.sqrt 240 * binaryBase false
    rw [a,c,binaryBase,mul_div_cancel₀ _ (by positivity)]
    norm_num

theorem sqrt_total (r : Bool) (n : ℕ) :
    (∑ c : Fin n → Bool, Real.sqrt (ratioWord r c) * trials r true c) =
      rate (paletteMode r) ^ n := by
  have g := Fintype.prod_sum (fun _ : Fin n => fun i => Real.sqrt (ratioAt r i) * flipLaw r true i)
  simp only [sqrt_rate r,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] at g
  rw [g]
  refine sum_congr rfl fun c _ => ?_
  rw [ratioWord,Real.sqrt_prod _ (fun i _ => (ratioAt_pos r (c i)).le)]
  rfl

theorem Layout.sqrt_mass (f : ∀ i, Frame (F i)) (h : l.hinges r F) :
    (∑ z, Real.sqrt (ratioWord r (l.tag r z)) * table F (l.branch true) z) =
      rate (paletteMode r)^n := by
  rw [l.collect r (fun c => Real.sqrt (ratioWord r c)),←sqrt_total]
  refine sum_congr rfl fun c _ => ?_
  rw [←l.trials f (fun k => (h k).extract)]

theorem Layout.sqrt_phase (f : ∀ i, Frame (F i)) (h : l.hinges r F) :
    0 ≤ ∑ z, Real.sqrt (ratioWord r (l.tag r z)) * (l.curve F z).re := by
  rw [l.collect r (fun c => Real.sqrt (ratioWord r c)) (fun z => (l.curve F z).re)]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (l.curve_mean f h _)

assert_kernel_only Layout.sqrt_mass
assert_kernel_only Layout.sqrt_phase

end
end TetraStereo.Clar.Hidden
