module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenEleven

@[expose] public section

/-! # A matching constructive cap within a factor eleven tenths -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {t d : ℝ} {k n : ℕ}

private theorem discrete (h : 1/10 ≤ (k:ℝ)*(3/5:ℝ)^n) :
    100*(4*(k:ℝ)+1) ≤ 4205*(k:ℝ)^2*(3/5:ℝ)^n := by
  by_cases g : 5 ≤ k
  · have u : (5:ℝ) ≤ k := by exact_mod_cast g
    linarith only [u,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)]
  have v : n ≤ 7 := by
    by_contra w
    have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) (by omega : 8 ≤ n)
    have q : (k:ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
    have f := mul_le_mul q e (by positivity) (by norm_num)
    linarith only [h,f]
  have a : k ≤ 4 := by omega
  interval_cases k <;> interval_cases n <;> norm_num at h <;> norm_num

private theorem above {x c : ℝ} (h : 1 ≤ x) (a : 0 < c) (p : 0 ≤ t)
    (w : 5 ≤ 4*(4*x+1)*c^2) (q : 100*(4*x+1) ≤ 4205*x^2*t^2)
    (e : (x-1)*t^2 ≤ 1/10) :
    1/3 ≤ t * (2*x*c*(1-(x-1)*t^2/3)) := by
  have g : 0 < x := by linarith
  have f := mul_le_mul_of_nonneg_right w (show 0 ≤ x^2*t^2 by positivity)
  have m : (1/3:ℝ)^2 ≤ (t*(2*x*c*(29/30)))^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4*x+1 by positivity)).mp
    linarith only [f,q]
  have u : 1/3 ≤ t*(2*x*c*(29/30)) := by
    nlinarith only [m,show 0 ≤ t*(2*x*c*(29/30)) by positivity]
  exact u.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith : 29/30 ≤ 1-(x-1)*t^2/3) (by positivity)) p)

theorem ten (lo : 0 ≤ t) (hi : t ≤ 1) (h : t^2 = (3/5:ℝ)^n)
    (e : 1/10 ≤ k*t^2) : 2/3 ≤ majority t (2*k) := by
  induction k with
  | zero => norm_num at e
  | succ k ih =>
    by_cases u : 1/10 ≤ (k:ℝ)*t^2
    · rw [tie_gain lo hi]
      apply (ih u).trans
      exact le_add_of_nonneg_right (by have := sub_nonneg.mpr (pow_le_one₀ lo hi (n:=2)); positivity)
    rw [series_eq lo hi]
    have f := series_lower (pow_le_one₀ lo hi (n:=2)) (k+1)
    have g := discrete (n := n) (k := k+1) (by rwa [←h])
    rw [←h] at g
    have s := above (by simp : (1:ℝ) ≤ ↑(k+1)) (central_pos (k+1)) lo
      (central_bounds (Nat.succ_pos k)).1 g (by rw [Nat.cast_succ]; linarith)
    linarith only [s,mul_le_mul_of_nonneg_left f lo]

assert_kernel_only ten

end
end TetraStereo.Clar.Hidden
