module

public import TetraStereo.Engine.RingRotorSplitWindow
public import TetraStereo.Engine.RingRotorSplitForced

@[expose] public section

/-! # Three small-noise regimes of the position information -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Window
open Filter Topology Real Bridge Launch

def limitInfo (a r b : ℝ) := 2*g a r/(D a r b + gap a r b)

variable {a r b : ℝ}

theorem gap_strict (ha : 0 ≤ a) (hr : 0 < r) (hb : 0 < b) :
    |D a r b| < gap a r b := by
  have hg : 0 < g a r := by unfold g; positivity
  have hn : 0 ≤ gap a r b := sqrt_nonneg _
  nlinarith only [gap_sq a r b, sq_abs (D a r b), abs_nonneg (D a r b),
    hn, show 0 < 4*b^2*g a r by positivity]

theorem constant_limit (ha : 0 ≤ a) (hr : 0 < r) (hb : 0 < b) :
    Tendsto (fun n => info a (b^2) (List.replicate n r)) atTop (𝓝 (limitInfo a r b)) := by
  have hd := gap_strict ha hr hb
  have hg := lt_of_le_of_lt (abs_nonneg _) hd
  have hu : ratio a r b < 1 := sub_lt_self _ (div_pos hg (root_pos a r b))
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_bounds a r b).1 hu
  have hp : 0 < D a r b + gap a r b := by linarith [(abs_lt.mp hd).1]
  have H := ((hz.const_sub 1).const_mul (2*g a r)).div
    ((hz.const_mul (gap a r b-D a r b)).const_add (D a r b+gap a r b))
    (by simpa using hp.ne' : D a r b+gap a r b + (gap a r b-D a r b)*0 ≠ 0)
  simpa [closed a r b hg, limitInfo, Pi.div_def] using H

theorem D_limit (a r : ℝ) :
    Tendsto (D a r) (𝓝[>] 0) (𝓝 (1-r^2)) := by
  have h : Continuous (D a r) := by unfold D A B; fun_prop
  simpa [D,A,B] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem gap_limit (a r : ℝ) : Tendsto (gap a r) (𝓝[>] 0) (𝓝 |1-r^2|) := by
  have h : Continuous (gap a r) := by unfold gap D A B; fun_prop
  simpa [gap,D,A,B, Real.sqrt_sq_eq_abs] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto


theorem subcritical (a : ℝ) (hr : 0 < r) (hl : r < 1) :
    Tendsto (limitInfo a r) (𝓝[>] 0) (𝓝 (g a r/(1-r^2))) := by
  have hp : 0 < 1-r^2 := by nlinarith
  have h := (D_limit a r).add (gap_limit a r)
  rw [abs_of_pos hp] at h
  have H := (tendsto_const_nhds (x := 2*g a r)).div h (by positivity)
  rwa [show 2*g a r / (1-r^2+(1-r^2)) = g a r / (1-r^2) by rw [← two_mul]; field_simp] at H

theorem rationalized (ha : 0 ≤ a) (hr : 0 < r) (hb : 0 < b) :
    b^2 * limitInfo a r b = (gap a r b - D a r b)/2 := by
  have hp : 0 < D a r b + gap a r b := by
    linarith [(abs_lt.mp (gap_strict ha hr hb)).1]
  unfold limitInfo
  field_simp
  nlinarith only [gap_sq a r b]

theorem supercritical (ha : 0 ≤ a) (hr : 1 < r) :
    Tendsto (fun b => b^2*limitInfo a r b) (𝓝[>] 0) (𝓝 (r^2-1)) := by
  have H := ((gap_limit a r).sub (D_limit a r)).div_const 2
  rw [abs_of_neg (by nlinarith : 1-r^2 < 0),
    show (-(1-r^2)-(1-r^2))/2 = r^2-1 by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (rationalized ha (by linarith : 0 < r) hb).symm

theorem midpoint (ha : 0 ≤ a) :
    Tendsto (fun b => b*limitInfo a 1 b) (𝓝[>] 0) (𝓝 (1+a)) := by
  have ht : Tendsto (fun b : ℝ => b*(1-a^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (1-a^2)
  have H := ((((ht.pow 2).add_const (4*g a 1)).sqrt).sub ht).div_const 2
  rw [show (√((0:ℝ)^2 + 4*g a 1)-0)/2 = 1+a by
    rw [show (0:ℝ)^2 + 4*g a 1 = (2*(1+a))^2 by unfold g; ring,
      Real.sqrt_sq (by positivity)]; ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 0 < b at hb
  apply mul_left_cancel₀ hb.ne'
  rw [← mul_assoc, ← sq, rationalized ha one_pos hb, gap,
    show D a 1 b = b*(b*(1-a^2)) by unfold D A B; ring,
    show (b*(b*(1-a^2)))^2+4*b^2*g a 1 = b^2*((b*(1-a^2))^2+4*g a 1) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  ring

end TetraStereo.Engine.RingSaddle.Window
