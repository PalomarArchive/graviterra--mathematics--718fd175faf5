module

public import TetraStereo.Engine.RingRotorSplitSwitchLaw
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Rare flips on a logarithmic grid

The parity change in a cell of log width t/n has probability
(1 − exp(−2t/n))/2. A recurrence in the target count gives the
Poisson masses without invoking a probabilistic limit theorem.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Switch

def rare (t : ℝ) (n : ℕ) := (1 - exp (-2*t/(n:ℝ))) / 2

def bin (p : ℝ) (n k : ℕ) := (n.choose k : ℝ) * (p/(1-p))^k * (1-p)^n

def mass (t : ℝ) (k : ℕ) := exp (-t) * t^k / k.factorial

theorem rare_lt (t : ℝ) (n : ℕ) : rare t n < 1 := by
  unfold rare
  linarith [exp_pos (-2*t/(n:ℝ))]

theorem bin_step {p : ℝ} (hp : p < 1) (n k : ℕ) :
    bin p (n+1) (k+1) = bin p n k * p + bin p n (k+1) * (1-p) := by
  unfold bin
  rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ,pow_succ]
  have hx := (sub_pos.mpr hp).ne'
  field_simp

theorem rare_limit (t : ℝ) : Tendsto (fun n : ℕ => n * rare t n) atTop (𝓝 t) := by
  let f := fun u : ℝ => (1 - exp (-2*t*u)) / 2
  have hf : HasDerivAt f t 0 := by
    convert (((((hasDerivAt_id' (0:ℝ)).const_mul (-2*t)).exp).const_sub 1).div_const 2)
      using 1
    simp
  have hu : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact ne_of_gt (by positivity)
  simpa only [rare, zero_mul, one_mul, Function.comp_def, f, zero_add, mul_zero, exp_zero, sub_self, zero_div, sub_zero,
    smul_eq_mul, mul_one_div, one_div, inv_inv, div_eq_mul_inv] using
    hf.tendsto_slope_zero.comp hu

theorem rare_zero (t : ℝ) : Tendsto (rare t) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => -2*t/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => Real.exp (-2*t/(n:ℝ))) atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp hl
  unfold rare
  simpa only [Real.exp_zero,sub_self,zero_div] using (tendsto_const_nhds (x := (1:ℝ)) |>.sub he).div_const 2

theorem bin_next {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    bin p n (k+1) = bin p n k * ((n:ℝ)*p - (k:ℝ)*p) / (1-p) / (k+1:ℝ) := by
  have he := congrArg (fun q : ℕ => (q:ℝ)) (Nat.choose_succ_right_eq n k)
  push_cast [hk] at he
  rw [eq_div_iff (by positivity : (k+1:ℝ) ≠ 0)]
  unfold bin
  rw [pow_succ]
  simp only [div_eq_mul_inv]
  linear_combination (p * (1-p)⁻¹ * (p * (1-p)⁻¹)^k * (1-p)^n) * he

theorem bin_limit (t : ℝ) (k : ℕ) :
    Tendsto (fun n => bin (rare t n) n k) atTop (𝓝 (mass t k)) := by
  induction k with
  | zero =>
    have hl : Tendsto (fun n : ℕ => (n:ℝ) * (-rare t n)) atTop (𝓝 (-t)) := by
      simpa [mul_neg] using (rare_limit t).neg
    simpa [bin,mass,sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hl
  | succ k ih =>
    have hl := (ih.mul ((rare_limit t).sub ((rare_zero t).const_mul (k:ℝ)))).div
      (tendsto_const_nhds.sub (rare_zero t)) (by norm_num : (1:ℝ)-0 ≠ 0)
    have hv := hl.div_const (k+1:ℝ)
    have he : mass t k * (t - k*0) / (1-0) / (k+1:ℝ) = mass t (k+1) := by
      simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring
    rw [he] at hv
    exact hv.congr' ((eventually_ge_atTop k).mono fun n hn => (bin_next hn _).symm)

assert_kernel_only bin_step
assert_kernel_only bin_limit
end TetraStereo.Engine.RingSaddle.Switch
