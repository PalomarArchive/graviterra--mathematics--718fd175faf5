module

public import TetraStereo.Engine.RingRotorSplitExitPair

@[expose] public section

/-!
# The intersection formula and a nonasymptotic two-scale bound

All thresholds in the closed unit square are covered, including the
boundaries of the three regions in the piecewise survival function.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.SplitExit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {K v a L D x y b R c : ℝ} {n : ℕ} {N : Option ℕ}

def survival (c x y : ℝ) :=
  (1-x)*(1-y) + min x (c*y) * min (1-x) (c*(1-y)) / c

theorem branches (hc : 1 < c) (x y : ℝ) :
    survival c x y =
      if c*y ≤ x then 1-x else
      if c*y ≥ x+c-1 then 1-y else (1-x)*(1-y+x/c) := by
  have hp := zero_lt_one.trans hc
  unfold survival
  split
  · rw [min_eq_right (by linarith : c*y ≤ x), min_eq_left (by linarith)]
    field_simp
    ring
  · rw [min_eq_left (by linarith : x ≤ c*y)]
    split
    · rw [min_eq_right (by linarith)]
      field_simp
      ring
    · rw [min_eq_left (by linarith)]
      field_simp

theorem residual_mono (hk : 0 ≤ K) (hv : 0 < v) (hr : 0 ≤ R) (hle : R ≤ L) :
    residual K v R n ≤ residual K v L n :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hr hk)
    (add_le_add hle le_rfl) _) (by positivity)

theorem Clock.meet_error (H : Clock μ X K v) (hL : 0 < L) (hD : L ≤ D)
    (hr : R ≤ L) (hh : b ∈ Icc (0:ℝ) R) (hk : K ≤ L) (hn : 0 < n) (a : ℝ) :
    |((∫ ω, (stopped X R b n ω)^2 ∂μ) - b*(R-b))/(L*D)| ≤
      2*budget a K v L n := by
  have hD' := hL.trans_le hD
  have h₀ := hh.1.trans hh.2
  have hv := H.nondegenerate
  have hK := H.nonneg
  have hs : 0 ≤ residual K v L n := by unfold residual; positivity
  have ht : R^2 ≤ L*D :=
    (pow_le_pow_left₀ h₀ hr 2).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hD hL.le)
  rw [abs_div,abs_of_pos (mul_pos hL hD')]
  refine (div_le_div_of_nonneg_right (H.square_error hh hn) (mul_pos hL hD').le).trans ?_
  rw [add_div]
  have he : K*(R+K)/(L*D) ≤ 2*K/L := by
    rw [← div_div,div_right_comm,div_le_div_iff_of_pos_right hL,div_le_iff₀ hD']
    nlinarith only [mul_le_mul_of_nonneg_left (show R+K ≤ 2*D by linarith) hK]
  have hf : R^2 * residual K v R n / (L*D) ≤ residual K v L n := by
    rw [div_le_iff₀' (mul_pos hL hD')]
    exact mul_le_mul ht (residual_mono hK hv h₀ hr)
      (by unfold residual; positivity) (by positivity)
  have hd := div_nonneg (log_nonneg (charge_gt a K n).le) hL.le
  unfold budget
  rw [add_div]
  rw [mul_div_assoc 2 K L] at he
  linarith only [he,hf,hs,hd]

/-- A single finite error estimate for the whole joint survival function. -/
theorem Clock.two_bound (H : Clock μ X K v) (ha : 0 ≤ a)
    (hc : 1 < c) (hL : 0 < L) (hk : K ≤ L)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hn : 0 < n) (hb : beyond n N) :
    |joint μ X a L (c*L) N x y - survival c x y| ≤
      7*budget a K v L n + 15*budget a K v (c*L) n := by
  let p := min x (c*y)
  let q := min (1-x) (c*(1-y))
  let r := (p+q)*L
  have hp := zero_lt_one.trans hc
  have hD := mul_pos hp hL
  have h₁ : 0 ≤ p := le_min hx.1 (mul_nonneg hp.le hy.1)
  have h₂ : 0 ≤ q := le_min (sub_nonneg.mpr hx.2) (mul_nonneg hp.le (sub_nonneg.mpr hy.2))
  have h₃ : p+q ≤ 1 := by
    unfold p q
    linarith only [min_le_left x (c*y),min_le_left (1-x) (c*(1-y))]
  have hr : r ≤ L := mul_le_of_le_one_left hL.le h₃
  have h₄ : p*L ∈ Icc (0:ℝ) r := ⟨by positivity,
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) hL.le⟩
  have hu : p*L = min (x*L) (y*(c*L)) := by
    unfold p
    rw [min_mul_of_nonneg _ _ hL.le]
    ring_nf
  have hl : p*L-r = max (x*L-L) (y*(c*L)-c*L) := by
    rw [show p*L-r = -(q*L) by unfold r; ring]
    unfold q
    rw [min_mul_of_nonneg _ _ hL.le,← max_neg_neg]
    ring_nf
  have he := H.joint_error ha hL hD hk hx hy hn hb
  rw [H.intersection (level_mem hL hx) (level_mem hD hy) hu hl n] at he
  have hg := H.meet_error hL (le_mul_of_one_le_left hL.le hc.le) hr h₄ hk hn a
  have hm : survival c x y = (1-x)*(1-y) + p*L*(r-p*L)/(L*(c*L)) := by
    change (1-x)*(1-y) + p*q/c = _
    unfold r
    field_simp
    ring
  rw [hm]
  have he' := abs_sub_le (joint μ X a L (c*L) N x y)
    ((1-x)*(1-y) + (∫ ω, (stopped X r (p*L) n ω)^2 ∂μ)/(L*(c*L)))
    ((1-x)*(1-y) + p*L*(r-p*L)/(L*(c*L)))
  rw [add_sub_add_left_eq_sub,← sub_div] at he'
  exact he'.trans (by linarith only [hg,he])

assert_kernel_only branches
assert_kernel_only Clock.two_bound
end TetraStereo.Engine.RingSaddle.SplitExit
