module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTilting

@[expose] public section

/-! # A telescoping envelope for two crossing exponentials -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def limit (a : ℝ) := 1/(1-Real.exp (-a))

def shelf (a x : ℝ) := min (Real.exp (a*x)) 1 * limit a

def decay (a b x : ℝ) := min (Real.exp (a*x)) (Real.exp (b*(-x)))

def stepAt (a b x : ℝ) := shelf a (x-1) - shelf b (-x)

theorem limit_pos {a : ℝ} (p : 0 < a) : 0 < limit a :=
  div_pos zero_lt_one (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p)))

theorem shelf_range {a : ℝ} (p : 0 < a) (x : ℝ) :
    0 ≤ shelf a x ∧ shelf a x ≤ limit a :=
  ⟨mul_nonneg (le_min (Real.exp_pos _).le zero_le_one) (limit_pos p).le,
    mul_le_of_le_one_left (limit_pos p).le (min_le_right _ _)⟩

theorem shelf_nonneg {a : ℝ} (p : 0 < a) (x : ℝ) : 0 ≤ shelf a x - shelf a (x-1) := by
  apply sub_nonneg.mpr
  apply mul_le_mul_of_nonneg_right _ (limit_pos p).le
  exact min_le_min (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_self _ zero_le_one) p.le)) le_rfl

theorem shelf_eq {a x : ℝ} (p : 0 < a) (u : x ≤ 0) :
    shelf a x - shelf a (x-1) = Real.exp (a*x) := by
  have t : a*(x-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p.le (by linarith)
  have y := mul_nonpos_of_nonneg_of_nonpos p.le u
  rw [shelf,shelf,min_eq_left (Real.exp_le_one_iff.mpr y),min_eq_left (Real.exp_le_one_iff.mpr t),
    show a*(x-1) = a*x + -a by ring,Real.exp_add,←sub_mul,limit]
  have f := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p))
  field_simp

theorem bridge_step {a b : ℝ} (p : 0 < a) (q : 0 < b) (x : ℝ) :
    decay a b x ≤ stepAt a b (x+1) - stepAt a b x := by
  unfold stepAt
  rw [add_sub_cancel_right,show -(x+1) = -x-1 by ring]
  rcases le_total x 0 with h|h
  · apply (min_le_left _ _).trans
    linarith only [shelf_eq p h,shelf_nonneg q (-x)]
  apply (min_le_right _ _).trans
  linarith only [shelf_eq q (neg_nonpos.mpr h),shelf_nonneg p x]

theorem geometric {a b : ℝ} (p : 0 < a) (q : 0 < b) (t : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), decay a b (centered t n i)) ≤ limit a + limit b := by
  let F (i) := stepAt a b (centered t n i)
  have e (i) : decay a b (centered t n i) ≤ F (i+1) - F i := by
    have h : centered t n (i+1) = centered t n i + 1 := by unfold centered; push_cast; ring
    simp only [F,h]
    exact bridge_step p q _
  apply (sum_le_sum fun i _ => e i).trans
  rw [sum_range_sub]
  unfold F stepAt
  exact sub_le_sub (sub_le_self _ (shelf_range q _).1 |>.trans (shelf_range p _).2)
    (sub_le_sub (shelf_range p _).1 (shelf_range q _).2) |>.trans_eq (by ring)

assert_kernel_only geometric

end Bin

end
end TetraStereo.Clar.Hidden
