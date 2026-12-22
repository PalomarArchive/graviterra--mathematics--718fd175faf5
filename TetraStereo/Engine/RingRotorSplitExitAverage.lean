module

public import TetraStereo.Engine.RingRotorSplitExitCov
public import Mathlib.Analysis.SpecificLimits.FloorPow
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# A strong law from a one-sided bound on mixed moments

The input bounds apply to a normalized sequence indexed by geometric levels.
The second moments of its partial sums grow at most linearly. We pass to
square indices, then use monotonicity after a constant shift.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace TetraStereo.Engine.RingSaddle.SplitExit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_vanish {F : ℕ → Ω → ℝ} (hi : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ ω, ‖F i ω‖ ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => F i ω) atTop (𝓝 0) := by
  have hme (i : ℕ) : AEMeasurable (fun ω => ‖F i ω‖ₑ) μ := (hi i).1.eNorm
  have eqn (i : ℕ) : ∫⁻ ω, ‖F i ω‖ₑ ∂μ = ‖∫ ω, ‖F i ω‖ ∂μ‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, _root_.coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg (fun ω => abs_nonneg (F i ω)))]
    rfl
  have he : (∫⁻ ω, ∑' i, ‖F i ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hme, funext eqn]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hme) he] with ω hw
  have ha : Summable fun i => (‖F i ω‖₊ : ℝ) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hw.ne
  exact ha.of_norm.tendsto_atTop_zero

def momentCost (B c : ℝ) := B + 2*(B/(c-1))

variable {Z : ℕ → Ω → ℝ} {B c : ℝ}

theorem second_sum (hc : 1 < c) (hB : 0 ≤ B)
    (hi : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) μ)
    (hm : ∀ i j, i ≤ j → (∫ ω, Z i ω * Z j ω ∂μ) ≤ B * c^i / c^j)
    (m : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range m, Z i ω)^2) μ ∧
    (∫ ω, (∑ i ∈ Finset.range m, Z i ω)^2 ∂μ) ≤ m * momentCost B c := by
  have cp := zero_lt_one.trans hc
  induction m with
  | zero => simp
  | succ m ih =>
    let W := fun ω => ∑ i ∈ Finset.range m, Z i ω * Z m ω
    have hw : Integrable W μ := integrable_finsetSum _ (fun i _ => hi i m)
    have hw' : (∫ ω, W ω ∂μ) ≤ B/(c-1) := by
      unfold W
      rw [integral_finsetSum _ (fun i _ => hi i m)]
      refine (Finset.sum_le_sum (fun i h => hm i m (Finset.mem_range.mp h).le)).trans ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, geom_sum_eq hc.ne' m]
      have hp : 0 < c-1 := by linarith
      field_simp
      nlinarith
    have hz : Integrable (fun ω => (Z m ω)^2) μ := by simpa only [sq] using hi m m
    have hz' : (∫ ω, (Z m ω)^2 ∂μ) ≤ B := by
      simp only [sq]
      simpa only [mul_div_cancel_right₀ _ (by positivity : c^m ≠ 0)] using hm m m le_rfl
    have hs : Integrable (fun ω => (∑ i ∈ Finset.range m, Z i ω)^2 + 2*W ω) μ :=
      ih.1.add (hw.const_mul _)
    have he (ω : Ω) : (∑ i ∈ Finset.range (m+1), Z i ω)^2 =
        (∑ i ∈ Finset.range m, Z i ω)^2 + 2*W ω + (Z m ω)^2 := by
      rw [Finset.sum_range_succ]
      unfold W
      rw [← Finset.sum_mul]
      ring
    simp_rw [he]
    refine ⟨hs.add hz,?_⟩
    rw [integral_add hs hz, integral_add ih.1 (hw.const_mul _),integral_const_mul]
    push_cast
    rw [add_mul, one_mul]
    have hcost : momentCost B c = B + 2*(B/(c-1)) := rfl
    linarith only [ih.2,hz',hw',hcost]

theorem squares_ae (hc : 1 < c) (hB : 0 ≤ B)
    (hi : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) μ)
    (hm : ∀ i j, i ≤ j → (∫ ω, Z i ω * Z j ω ∂μ) ≤ B * c^i / c^j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n^2), Z i ω) / (n:ℝ)^2)
      atTop (𝓝 0) := by
  let F := fun (n : ℕ) (ω : Ω) => ((∑ i ∈ Finset.range (n^2), Z i ω) / (n:ℝ)^2)^2
  have hs := second_sum hc hB hi hm
  have hf (n : ℕ) : Integrable (F n) μ := by
    unfold F
    simp only [div_pow]
    exact (hs (n^2)).1.div_const _
  have hsum : Summable fun n => ∫ ω, ‖F n ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun ω => norm_nonneg (F n ω))) ?_
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (momentCost B c))
    intro n
    unfold F
    simp only [norm_eq_abs, abs_pow, sq_abs]
    simp only [div_pow,integral_div]
    have h := (hs (n^2)).2
    rw [Nat.cast_pow] at h
    refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
    by_cases hn : n = 0
    · simp [hn]
    · exact le_of_eq (by field_simp)
  filter_upwards [ae_vanish hf hsum] with ω hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hw.sqrt
  simpa only [F,Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.dist_eq,sub_zero] using h

theorem average_ae (hc : 1 < c) (hB : 0 ≤ B)
    (hi : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) μ)
    (hm : ∀ i j, i ≤ j → (∫ ω, Z i ω * Z j ω ∂μ) ≤ B * c^i / c^j)
    {b : ℝ} (hlo : ∀ᵐ ω ∂μ, ∀ i, -b ≤ Z i ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Z i ω) / (n:ℝ))
      atTop (𝓝 0) := by
  filter_upwards [squares_ae hc hB hi hm,hlo] with ω hw hl
  let u := fun n : ℕ => (∑ i ∈ Finset.range n, Z i ω) + n*b
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    unfold u
    rw [Finset.sum_range_succ]
    push_cast
    linarith only [hl n]
  have ht : Tendsto (fun n : ℕ => u n / (n:ℝ)) atTop (𝓝 b) := by
    apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div u b hu
    intro a ha
    refine ⟨fun n => n^2,?_,tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0),?_⟩
    · have hp : 0 < a-1 := by linarith
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (3/(a-1))),
        eventually_ge_atTop 1] with n hn hn'
      have hg := (div_le_iff₀ hp).mp hn
      have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
      push_cast
      nlinarith only [hn₁,mul_le_mul_of_nonneg_left hg (zero_le_one.trans hn₁)]
    · have hh := hw.add_const b
      rw [zero_add] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      unfold u
      push_cast
      field_simp
  have hh := ht.sub_const b
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold u
  field_simp
  ring

assert_kernel_only average_ae
end TetraStereo.Engine.RingSaddle.SplitExit
