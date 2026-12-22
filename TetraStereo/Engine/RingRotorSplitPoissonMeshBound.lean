module

public import TetraStereo.Engine.RingRotorSplitPoissonMeshLocal
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Deterministic domination of the discounted kernels

All positive-range transition weights are in (0,1]. The opposite-sign
case uses Cauchy's mean value theorem against squared range.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener.GridWeight

variable {k x y : ℝ}

private theorem sinh_scale (hk : 0 < k) (hx : 0 < x) (hxy : x < y) :
    y * sinh (k*x) ≤ x * sinh (k*y) := by
  have hd : ∀ t, HasDerivAt (fun t => sinh (k*t)) (k*cosh (k*t)) t :=
    fun t => by simpa only [mul_one,mul_comm] using ((hasDerivAt_id' t).const_mul k).sinh
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun t => sinh (k*t))
    (fun t => k*cosh (k*t)) hx (by fun_prop) (fun t _ => hd t)
  obtain ⟨v,hv,hf⟩ := exists_hasDerivAt_eq_slope (fun t => sinh (k*t))
    (fun t => k*cosh (k*t)) hxy (by fun_prop) (fun t _ => hd t)
  rw [mul_zero,sinh_zero,sub_zero,sub_zero] at he
  have huv := hu.2.trans hv.1
  have hmi : k*cosh (k*u) ≤ k*cosh (k*v) := by
    apply mul_le_mul_of_nonneg_left _ hk.le
    rw [cosh_le_cosh,abs_of_pos (mul_pos hk hu.1),abs_of_pos (mul_pos hk (hu.1.trans huv))]
    exact mul_le_mul_of_nonneg_left huv.le hk.le
  rw [he,hf,div_le_div_iff₀ hx (sub_pos.mpr hxy)] at hmi
  linarith

theorem same_le (hk : 0 < k) (hx : 0 < x) (hxy : x < y) : same k x y ≤ 1 := by
  have hy := hx.trans hxy
  have hc : cosh (k*x/2) / cosh (k*y/2) ≤ 1 := by
    rw [div_le_one (cosh_pos _), cosh_le_cosh,abs_of_pos (by positivity),
      abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy.le hk.le) (by norm_num)
  have hs : sinh (k*x/2) / sinh (k*y/2) ≤ x/y := by
    rw [div_le_div_iff₀ (by positivity) hy,mul_comm _ y]
    simpa only [div_mul_eq_mul_div] using sinh_scale (half_pos hk) hx hxy
  apply (div_le_one (by positivity : 0 < 1+(x/y)^2)).mpr
  exact add_le_add (pow_le_one₀ (by positivity) hc) (pow_le_pow_left₀ (by positivity) hs _)

theorem flip_le_factor (hk : 0 < k) (hx : 0 < x) (hxy : x < y) :
    flip k x y ≤ factor k y := by
  have hy := hx.trans hxy
  obtain ⟨z,hz,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => cosh (k*t)) (fun t => k*sinh (k*t)) hxy (by fun_prop) (fun t _ => by
      simpa only [mul_one,mul_comm] using ((hasDerivAt_id' t).const_mul k).cosh)
    (fun t => t^2) (fun t => 2*t) (by fun_prop) (fun t _ => by
      simpa using! hasDerivAt_pow 2 t)
  have hp := hx.trans hz.1
  have hs := sinh_scale hk hp hz.2
  have hd := sub_pos.mpr hxy
  have h₁ := factor_pos hk hx
  have h₂ := factor_pos hk hy
  have h₃ := sinh_pos_iff.mpr (mul_pos hk hx)
  have h₄ := sinh_pos_iff.mpr (mul_pos hk hy)
  have hm : flip k x y = (k*y^2*sinh (k*z)) / (z*sinh (k*y)^2) := by
    apply (mul_right_cancel₀ h₁.ne')
    apply (div_left_inj₀ h₂.ne').mp
    rw [flip_ratio hk hx hxy,factor,factor]
    field_simp
    rw [mul_comm k y,mul_comm k x] at he
    linear_combination -he
  rw [hm,factor]
  field_simp
  linarith

theorem cell_pos (hk : 0 < k) (hx : 0 < x) (hxy : x < y) (u v : ℝ) :
    0 < cell k x y u v := by
  unfold cell
  split
  · exact same_pos hk hx (hx.trans hxy)
  · exact flip_pos hk hx hxy

theorem cell_le (hk : 0 < k) (hx : 0 < x) (hxy : x < y) (u v : ℝ) :
    cell k x y u v ≤ 1 := by
  unfold cell
  split
  · exact same_le hk hx hxy
  · exact (flip_le_factor hk hx hxy).trans (factor_le hk (hx.trans hxy))

theorem weight_mem (hk : 0 < k) {n : ℕ} {r : ℕ → ℝ} (hr : 0 < r 0)
    (hlt : ∀ i < n, r i < r (i+1)) (Y : ℕ → ℝ) :
    weight k r Y n ∈ Ioc (0 : ℝ) 1 := by
  have hp : ∀ i ≤ n, 0 < r i := by
    intro i hi
    induction i with
    | zero => exact hr
    | succ j ih => exact (ih (by omega)).trans (hlt j hi)
  have hc : ∀ i ∈ Finset.range n, 0 < cell k (r i) (r (i+1)) (Y i) (Y (i+1)) :=
    fun i hi => cell_pos hk (hp i (Finset.mem_range.mp hi).le) (hlt i (Finset.mem_range.mp hi)) _ _
  exact ⟨Finset.prod_pos hc,Finset.prod_le_one₀ (fun i hi => (hc i hi).le)
    (fun i hi => cell_le hk (hp i (Finset.mem_range.mp hi).le) (hlt i (Finset.mem_range.mp hi)) _ _)⟩

assert_kernel_only weight_mem
end TetraStereo.Engine.RingSaddle.Wiener.GridWeight
end
