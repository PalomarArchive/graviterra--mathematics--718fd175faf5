module

public import TetraStereo.Engine.RingRotorSplitPoissonKernel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Normalized sign-grid transition ratios

The two multipliers of the discounted kernel give weights relative to
the original same-sign and opposite-sign probabilities. Extract the
endpoint ratio F(y)/F(x), which telescopes, before passing to a fine grid.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener.GridWeight

def factor (k x : ℝ) := k*x / sinh (k*x)
def same (k x y : ℝ) :=
  ((cosh (k*x/2) / cosh (k*y/2))^2 + (sinh (k*x/2) / sinh (k*y/2))^2) /
    (1+(x/y)^2)
def flip (k x y : ℝ) :=
  ((cosh (k*x/2) / cosh (k*y/2))^2 - (sinh (k*x/2) / sinh (k*y/2))^2) /
    (1-(x/y)^2)
def cell (k x y u v : ℝ) := if u = v then same k x y else flip k x y
def weight (k : ℝ) (r Y : ℕ → ℝ) (n : ℕ) :=
  ∏ i ∈ Finset.range n, cell k (r i) (r (i+1)) (Y i) (Y (i+1))

variable {k x y c d : ℝ}

theorem factor_pos (hk : 0 < k) (hx : 0 < x) : 0 < factor k x :=
  div_pos (mul_pos hk hx) (sinh_pos_iff.mpr (mul_pos hk hx))

theorem factor_le (hk : 0 < k) (hx : 0 < x) : factor k x ≤ 1 :=
  (div_le_one (sinh_pos_iff.mpr (mul_pos hk hx))).mpr
    (Real.self_le_sinh_iff.mpr (mul_pos hk hx).le)

private theorem half_angles (z : ℝ) :
    cosh (z/2)^2 = (cosh z + 1) / 2 ∧ sinh (z/2)^2 = (cosh z - 1) / 2 := by
  have h := cosh_two_mul (z/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  constructor <;> linarith only [h,cosh_sq_sub_sinh_sq (z/2)]

theorem same_ratio (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    same k x y * factor k x / factor k y =
      (1+(cosh (k*(y-x))-1)/(sinh (k*x)*sinh (k*y))) /
      (1+(y-x)^2/(2*x*y)) := by
  have hp := mul_pos hk hy
  have h₁ : 0 < cosh (k*y)-1 := sub_pos.mpr (one_lt_cosh.mpr hp.ne')
  have h₂ : 0 < cosh (k*y)+1 := by positivity
  have h₃ := sinh_pos_iff.mpr (mul_pos hk hx)
  have h₄ := sinh_pos_iff.mpr hp
  rw [same,factor,factor,div_pow,div_pow,(half_angles _).1,(half_angles _).2,
    (half_angles _).1,(half_angles _).2,mul_sub,cosh_sub]
  field_simp
  rw [sinh_sq (k*y)]
  ring

theorem flip_ratio (hk : 0 < k) (hx : 0 < x) (hxy : x < y) :
    flip k x y * factor k x / factor k y =
      (2*x*y / (x+y)) * ((cosh (k*y)-cosh (k*x)) / (y-x)) /
        (sinh (k*x)*sinh (k*y)) := by
  have hy := hx.trans hxy
  have hp := mul_pos hk hy
  have h₁ : 0 < cosh (k*y)-1 := sub_pos.mpr (one_lt_cosh.mpr hp.ne')
  have h₂ : 0 < cosh (k*y)+1 := by positivity
  have h₃ := sinh_pos_iff.mpr (mul_pos hk hx)
  have h₄ := sinh_pos_iff.mpr hp
  have h₅ := sub_pos.mpr hxy
  have h₆ : 0 < 1-(x/y)^2 := sub_pos.mpr
    (pow_lt_one₀ (div_pos hx hy).le ((div_lt_one hy).mpr hxy) (by decide))
  have h₇ : 0 < y^2-x^2 := sub_pos.mpr (pow_lt_pow_left₀ hxy hx.le (by decide))
  rw [flip,factor,factor,div_pow,div_pow,(half_angles _).1,(half_angles _).2,
    (half_angles _).1,(half_angles _).2]
  field_simp
  rw [sinh_sq (k*y)]
  ring

def between (k x y z : ℝ) :=
  (2*x*y / (x+y)) * (k * sinh (k*z)) / (sinh (k*x)*sinh (k*y))

theorem flip_between (hk : 0 < k) (hx : 0 < x) (hxy : x < y) :
    ∃ z ∈ Ioo x y, flip k x y * factor k x / factor k y = between k x y z := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun u => cosh (k*u))
    (fun u => k*sinh (k*u)) hxy (by fun_prop) (fun u _ => by
      simpa only [mul_one,mul_comm] using ((hasDerivAt_id' u).const_mul k).cosh)
  exact ⟨z,hz,by rw [flip_ratio hk hx hxy,between,he]⟩

end TetraStereo.Engine.RingSaddle.Wiener.GridWeight
end
