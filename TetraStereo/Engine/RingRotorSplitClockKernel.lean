module

public import TetraStereo.KernelOnly
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Extracting two moments from an infinite exponential transform

Use forward differences at zero rather than differentiating through the
infinite product. The log difference at twice the argument is itself a
nonnegative log sum with a summable quadratic majorant.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Clock

def diff (s x : ℝ) := (1 - Real.exp (-(s*x))) / s

def logStep (s x : ℝ) := Real.log (1+s*x) / s

theorem diff_bounds {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x/(1+s*x) ≤ diff s x ∧ diff s x ≤ x := by
  have h := Real.add_one_le_exp (s*x)
  have he := Real.add_one_le_exp (-(s*x))
  unfold diff
  constructor
  · rw [Real.exp_neg,le_div_iff₀ hs]
    have hi := one_div_le_one_div_of_le (by positivity : 0 < 1+s*x)
      (show 1+s*x ≤ Real.exp (s*x) by linarith)
    rw [one_div,one_div] at hi
    have hm : x/(1+s*x)*s = 1-(1+s*x)⁻¹ := by field_simp; ring
    linarith
  · rw [div_le_iff₀ hs]
    linarith

theorem logStep_bounds {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x/(1+s*x) ≤ logStep s x ∧ logStep s x ≤ x := by
  have hp : 0 < 1+s*x := by positivity
  unfold logStep
  rw [le_div_iff₀ hs,div_le_iff₀ hs]
  have hm : x/(1+s*x)*s = 1-(1+s*x)⁻¹ := by field_simp; ring
  constructor
  · rw [hm]
    exact Real.one_sub_inv_le_log_of_pos hp
  · linarith [Real.log_le_sub_one_of_pos hp]

theorem squeeze {f : ℝ → ℝ → ℝ}
    (hb : ∀ {s x : ℝ}, 0 < s → 0 ≤ x → x/(1+s*x) ≤ f s x ∧ f s x ≤ x)
    {g y : ℝ → ℝ} {x : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s ∧ 0 ≤ y s) :
    Tendsto (fun s => f (g s) (y s)) (𝓝[>] 0) (𝓝 x) := by
  have hl := hy.div ((hg.mul hy).const_add 1) (by simp)
  simp only [zero_mul,add_zero,div_one] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hy
    (hp.mono fun _ h => (hb h.1 h.2).1) (hp.mono fun _ h => (hb h.1 h.2).2)

theorem diff_lim {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun s => diff s x) (𝓝[>] 0) (𝓝 x) :=
  squeeze diff_bounds nhdsWithin_le_nhds tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with s hs using ⟨hs,hx⟩)

variable {ι : Type*} {a : ι → ℝ}

def exponent (a : ι → ℝ) (s : ℝ) := ∑' i, Real.log (1+s*a i)
def lap (a : ι → ℝ) (s : ℝ) := Real.exp (-exponent a s)
def slope (a : ι → ℝ) (s : ℝ) := (1-lap a s)/s
def square (a : ι → ℝ) (s : ℝ) := (1-2*lap a s + lap a (2*s))/s^2

theorem log_sum (ha : ∀ i, 0 ≤ a i) (h : Summable a) {s : ℝ} (hs : 0 < s) :
    Summable (fun i => Real.log (1+s*a i)) :=
  Summable.of_nonneg_of_le (fun i => Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg hs.le (ha i)))) (fun i => by
      have hi := ha i
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+s*a i)]) (h.mul_left s)

theorem lap_range (ha : ∀ i, 0 ≤ a i) {s : ℝ} (hs : 0 < s) :
    0 < lap a s ∧ lap a s ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (tsum_nonneg fun i => Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg hs.le (ha i)))))⟩

theorem slope_bounds (ha : ∀ i, 0 ≤ a i) (h : Summable a) {s : ℝ} (hs : 0 < s) :
    0 ≤ slope a s ∧ slope a s ≤ ∑' i, a i := by
  have le : exponent a s / s ≤ ∑' i, a i := by
    unfold exponent
    rw [← tsum_div_const]
    exact ((log_sum ha h hs).div_const s).tsum_le_tsum
      (fun i => (logStep_bounds hs (ha i)).2) h
  have hn : 0 ≤ exponent a s / s := div_nonneg
    (tsum_nonneg fun i => Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hs.le (ha i)))) hs.le
  refine ⟨div_nonneg (sub_nonneg.mpr (lap_range ha hs).2) hs.le, le_trans ?_ le⟩
  simpa only [diff,mul_div_cancel₀ _ hs.ne',slope,lap] using (diff_bounds hs hn).2

/-- The ordinary and doubled log sums use exactly the same limit argument. -/
theorem normalized {g : ℝ → ℝ} {b : ℝ → ι → ℝ}
    (h : Summable a)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hb : ∀ i, Tendsto (fun s => b s i) (𝓝[>] 0) (𝓝 (a i)))
    (hp : ∀ s, 0 < s → 0 < g s ∧ ∀ i, 0 ≤ b s i ∧ b s i ≤ a i) :
    Tendsto (fun s => (1-lap (b s) (g s))/g s) (𝓝[>] 0) (𝓝 (∑' i, a i)) := by
  let u := fun s => exponent (b s) (g s) / g s
  have hu : Tendsto u (𝓝[>] 0) (𝓝 (∑' i, a i)) := by
    simp only [u,exponent,← tsum_div_const]
    apply tendsto_tsum_of_dominated_convergence h
    · intro i
      refine squeeze logStep_bounds hg (hb i) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨(hp s hs).1,((hp s hs).2 i).1⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro i
      obtain ⟨h₁,h₂⟩ := hp s hs
      have hk := (h₂ i).1
      have he := logStep_bounds h₁ hk
      change ‖logStep (g s) (b s i)‖ ≤ a i
      rw [Real.norm_of_nonneg (le_trans (by positivity) he.1)]
      exact he.2.trans (h₂ i).2
  have hu' : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s ∧ 0 ≤ u s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨h₁,h₂⟩ := hp s hs
    refine ⟨h₁,div_nonneg (tsum_nonneg fun i => ?_) h₁.le⟩
    exact Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg h₁.le (h₂ i).1))
  apply (squeeze diff_bounds hg hu hu').congr'
  filter_upwards [hu'] with s hs
  simp only [diff,u,lap,mul_div_cancel₀ _ hs.1.ne']

theorem slope_lim (ha : ∀ i, 0 ≤ a i) (h : Summable a) :
    Tendsto (slope a) (𝓝[>] 0) (𝓝 (∑' i, a i)) :=
  normalized (b := fun _ => a) (g := id) h nhdsWithin_le_nhds
    (fun _ => tendsto_const_nhds) (fun _ hs => ⟨hs, fun i => ⟨ha i,le_rfl⟩⟩)

def corr (a : ι → ℝ) (s : ℝ) (i : ι) := a i ^ 2 / (1+2*s*a i)

theorem corr_bounds (ha : ∀ i, 0 ≤ a i) {s : ℝ} (hs : 0 < s) (i : ι) :
    0 ≤ corr a s i ∧ corr a s i ≤ a i ^ 2 := by
  have hi := ha i
  exact ⟨by unfold corr; positivity, div_le_self (sq_nonneg _) (le_add_of_nonneg_right
    (by positivity))⟩

theorem double_log (ha : ∀ i, 0 ≤ a i) (h : Summable a) {s : ℝ} (hs : 0 < s) :
    exponent (corr a s) (s^2) = 2*exponent a s - exponent a (2*s) := by
  unfold exponent
  rw [← tsum_mul_left, ← ((log_sum ha h hs).mul_left 2).tsum_sub
    (log_sum ha h (by positivity : 0 < 2*s))]
  apply tsum_congr
  intro i
  have hi := ha i
  have iden : 1+s^2*corr a s i = (1+s*a i)*(1+s*a i)/(1+2*s*a i) := by
    unfold corr
    field_simp
    ring
  rw [iden,Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),two_mul (Real.log _)]

theorem split_square (ha : ∀ i, 0 ≤ a i) (h : Summable a) {s : ℝ} (hs : 0 < s) :
    square a s = slope a s ^ 2 + lap a (2*s) * slope (corr a s) (s^2) := by
  have hm : lap a (2*s) * lap (corr a s) (s^2) = lap a s ^ 2 := by
    unfold lap
    rw [double_log ha h hs,← Real.exp_add,sq,← Real.exp_add]
    congr 1
    ring
  unfold square slope
  field_simp
  linarith

theorem square_bounds (ha : ∀ i, 0 ≤ a i) (h : Summable a)
    (h₂ : Summable (fun i => a i ^ 2)) {s : ℝ} (hs : 0 < s) :
    0 ≤ square a s ∧ square a s ≤ (∑' i, a i)^2 + ∑' i, a i^2 := by
  have he := corr_bounds ha hs
  have hu := fun i => (he i).1
  have hl := fun i => (he i).2
  have hi := Summable.of_nonneg_of_le hu hl h₂
  have hv := slope_bounds hu hi (by positivity : 0 < s^2)
  have hw := lap_range ha (by positivity : 0 < 2*s)
  have hy := slope_bounds ha h hs
  rw [split_square ha h hs]
  exact ⟨add_nonneg (sq_nonneg _) (mul_nonneg hw.1.le hv.1), add_le_add
    (pow_le_pow_left₀ hy.1 hy.2 _) ((mul_le_of_le_one_left hv.1 hw.2).trans
      (hv.2.trans (hi.tsum_le_tsum hl h₂)))⟩

theorem square_lim (ha : ∀ i, 0 ≤ a i) (h : Summable a)
    (h₂ : Summable (fun i => a i ^ 2)) :
    Tendsto (square a) (𝓝[>] 0) (𝓝 ((∑' i, a i)^2 + ∑' i, a i^2)) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hg : Tendsto (fun s => s^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using hid.pow 2
  have hb (i : ι) : Tendsto (fun s => corr a s i) (𝓝[>] 0) (𝓝 (a i^2)) := by
    have hl := (tendsto_const_nhds (x := a i ^ 2)).div
      (((hid.const_mul 2).mul_const (a i)).const_add 1) (by simp)
    simpa [corr] using! hl
  have ht := normalized h₂ hg hb
    (fun s hs => ⟨by positivity,corr_bounds ha hs⟩)
  have hu : Tendsto (fun s => 2*s) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hid.const_mul 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (by have : 0 < s := hs; exact mul_pos two_pos this : 0 < 2*s)
  have hv : Tendsto (fun s => lap a (2*s)) (𝓝[>] 0) (𝓝 1) := by
    have hl := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_nhdsWithin_iff.mp hu).1.mul ((slope_lim ha h).comp hu))
    simp only [zero_mul,sub_zero,Function.comp_def] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : 0 < s := hs
    rw [slope,mul_div_cancel₀ _ (by positivity),sub_sub_cancel]
  have hl := ((slope_lim ha h).pow 2).add (hv.mul ht)
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (split_square ha h hs).symm

assert_kernel_only slope_lim
assert_kernel_only square_lim
assert_kernel_only square_bounds

end TetraStereo.Engine.RingSaddle.Clock
end
