module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenOptimum
public import TetraStereo.Combinatorics.UniversalMolClarHiddenTen

@[expose] public section

/-! # Rational sample criterion and explicit finite constants for the optimal cap -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)}

theorem bias_sq (n : ℕ) : (bias n)^2 = (3/5:ℝ)^n := by
  rw [bias,←pow_mul,Nat.mul_comm,pow_mul,dom_base]

theorem bias_inverse (n : ℕ) : (5/3:ℝ)^n * (bias n)^2 = 1 := by
  rw [bias_sq,←mul_pow,show (5/3:ℝ)*(3/5) = 1 by norm_num,one_pow]

theorem Optimal.required (e : Optimal E n v w) (p : Plan E .potential v w k x y)
    (h : 2/3 ≤ success x y) : (5/3:ℝ)^n/11 < (k:ℝ) := by
  have a := bias_pos n
  have b := bias_lt e.positive
  have d : 1/11 < (k:ℝ) * (bias n)^2 := by
    by_contra! u
    exact (eleven a.le b.le u).not_ge (h.trans (e.cap p))
  apply (mul_lt_mul_iff_left₀ (pow_pos a 2)).mp
  rw [div_mul_eq_mul_div,bias_inverse]
  exact d

theorem Optimal.sufficient (e : Optimal E n v w)
    (h : (5/3:ℝ)^n/10 ≤ (k:ℝ)) : Enough (commonZ I) v w k := by
  have a := mul_le_mul_of_nonneg_right h (sq_nonneg (bias n))
  rw [div_mul_eq_mul_div,bias_inverse] at a
  obtain ⟨x,y,t,c,d,f⟩ := e.achieves k
  exact ⟨x,y,t,c,d,(ten (bias_pos n).le (bias_lt e.positive).le (bias_sq n) a).trans_eq f.symm⟩

/-- The right hand side uses rational arithmetic only. -/
theorem Optimal.two_thirds_iff (e : Optimal E n v w) (k : ℕ) :
    (∃ x y, Plan E .potential v w k x y ∧ 2/3 ≤ success x y) ↔
    1 ≤ 9 * (3/5:ℝ)^n * (series ((3/5:ℝ)^n) k)^2 := by
  have a := bias_pos n
  have b := bias_lt e.positive
  have s : 0 ≤ series ((bias n)^2) k := by
    exact sum_nonneg fun _ _ => mul_nonneg (central_pos _).le
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ a.le b.le)) _)
  rw [e.threshold,series_eq a.le b.le,←bias_sq]
  have j : 0 ≤ bias n * series ((bias n)^2) k := mul_nonneg a.le s
  constructor
  · intro u
    have z : 1/3 ≤ bias n * series ((bias n)^2) k := by linarith only [u]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) z 2]
  intro u
  have z : (1/3:ℝ)^2 ≤ (bias n * series ((bias n)^2) k)^2 := by linarith only [u]
  nlinarith only [j,z]

assert_kernel_only Optimal.required
assert_kernel_only Optimal.sufficient
assert_kernel_only Optimal.two_thirds_iff

end
end TetraStereo.Clar.Hidden
