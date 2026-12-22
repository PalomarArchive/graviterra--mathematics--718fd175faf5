module

public import TetraStereo.Engine.RingRotorSplitPoissonBrownianEvents
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

/-!
# How much is lost by recording only the largest n switches?

For any restart law the optimal predictor of the quadratic sum from the
largest n observed turn levels adds half the square of the last retained
level. Its residual mean square falls by a factor of five at each step.
At n = 0 the reference level is the prescribed terminal range.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Clock
namespace Turns

def estimate (C : ℝ) (n : ℕ) (x : Path) := part 1 n x + (prepend C x n)^2/2
def residual (C : ℝ) (n : ℕ) (x : Path) := total 1 x - estimate C n x
def keep (n : ℕ) (x : Path) (i : ℕ) := if i < n then x i else 0

@[fun_prop] theorem estimate_meas (C : ℝ) (n : ℕ) : Measurable (estimate C n) := by
  have hp : Measurable (fun x => prepend C x n) := by
    cases n with
    | zero => exact measurable_const
    | succ i => exact measurable_pi_apply i
  exact (part_meas 1 n).add ((hp.pow_const 2).div_const 2)

@[fun_prop] theorem residual_meas (C : ℝ) (n : ℕ) : Measurable (residual C n) :=
  (total_meas 1).sub (estimate_meas C n)

@[fun_prop] theorem keep_meas (n : ℕ) : Measurable (keep n) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < n
  · simpa only [keep,ite_eq_left hi] using (measurable_pi_apply i (X := fun _ : ℕ => ℝ))
  · simp [keep,hi]

theorem estimate_keep (C : ℝ) (n : ℕ) (x : Path) :
    estimate C n (keep n x) = estimate C n x := by
  have hh : part 1 n (keep n x) = part 1 n x :=
    Finset.sum_congr rfl fun i hi => by simp only [keep,ite_eq_left (Finset.mem_range.mp hi)]
  rw [estimate,estimate,hh]
  cases n <;> simp [prepend,keep]

theorem total_of_sum {x : Path} {s : ℝ} (h : HasSum (fun i => x i ^ 2) s) :
    total 1 x = s := by
  have hp := (tendsto_atTop_iSup (f := fun n => ENNReal.ofReal (part 1 n x))
    (fun _ _ h => ENNReal.ofReal_le_ofReal (part_mono 1 x h)))
  have ht : Tendsto (fun n => part 1 n x) atTop (𝓝 s) := by
    simpa [part] using h.tendsto_sum_nat
  rw [total,tendsto_nhds_unique hp (ENNReal.tendsto_ofReal ht),
    ENNReal.toReal_ofReal (ge_of_tendsto' ht (fun _ => part_pos _ _ _))]

theorem grow_residual {Ω : Type*} {r : Ω → Path} {ω : Ω} (C u : ℝ) (n : ℕ)
    (h : HasSum (fun i => (r ω i ^ 2)^1) (total 1 (r ω))) :
    residual C (n+1) (grow C r (u,ω)) = u^2 * residual C n (r ω) := by
  simp only [pow_one] at h
  have hs : HasSum (fun i => grow C r (u,ω) i ^ 2) (u^2 * (C^2 + total 1 (r ω))) := by
    simp only [grow,mul_pow]
    exact (prepend_sum C h).mul_left (u^2)
  rw [residual,total_of_sum hs,estimate,part_grow]
  simp only [prepend,grow,residual,estimate]
  ring

end Turns

open Turns
namespace Restart

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} {r : Ω → Path} {C : ℝ} [IsProbabilityMeasure μ]

theorem loss (h : Restart μ G C r) (n : ℕ) :
    (∫ ω, residual C n (r ω)^2 ∂μ) = C^4 / (4*5^n) := by
  induction n with
  | zero =>
    have hh := (h.moment (Or.inl rfl)).1
    have he (x : Path) : residual C 0 x ^ 2 = total 1 x ^2 - C^2 * total 1 x + C^4/4 := by
      simp only [Turns.residual,estimate,part,Finset.range_zero,Finset.sum_empty,prepend]
      ring
    simp only [he]
    have hm := h.mean2
    unfold quadratic at hm
    have hi : Integrable (fun ω => total 1 (r ω)^2 - C^2 * total 1 (r ω)) μ :=
      h.quad_second.1.integrable_sq.sub (hh.const_mul _)
    rw [integral_add hi (integrable_const _),
      integral_sub h.quad_second.1.integrable_sq (hh.const_mul _),
      integral_const_mul,integral_const,probReal_univ,h.quad_second.2,hm,smul_eq_mul]
    ring
  | succ n ih =>
    rw [h.transfer _ ((residual_meas C (n+1)).pow_const 2)]
    have he : (fun p : ℝ × Ω => residual C (n+1) (grow C r p) ^ 2) =ᵐ[restartMeasure μ]
        fun p => p.1^4 * residual C n (r p.2) ^ 2 := by
      have ha : ∀ᵐ p ∂restartMeasure μ,
          HasSum (fun i => (r p.2 i ^ 2)^1) (total 1 (r p.2)) :=
        Measure.quasiMeasurePreserving_snd.ae (h.sums (Or.inl rfl))
      filter_upwards [ha] with p hp
      rw [show p = (p.1,p.2) from rfl,grow_residual _ _ _ hp]
      ring
    rw [integral_congr_ae he,restartMeasure,
      integral_prod_mul (fun u : ℝ => u^4) (fun ω => residual C n (r ω)^2),
      ← intervalIntegral.integral_of_le zero_le_one,integral_pow,ih,pow_succ _ n]
    ring

/-- For tests depending only on the first n coordinates the displayed
identity gives orthogonality whenever the product is integrable, as for
the L² tests below. Lean also defines the integral as zero otherwise. -/
theorem centered (h : Restart μ G C r) (n : ℕ) (F : Path → ℝ) (hm : Measurable F)
    (hf : ∀ x y : Path, (∀ i < n, x i = y i) → F x = F y) :
    (∫ ω, residual C n (r ω) * F (r ω) ∂μ) = 0 := by
  induction n generalizing F with
  | zero =>
    have hc (x : Path) := hf x (fun _ => 0) (fun _ hi => by omega)
    simp only [Turns.residual,estimate,part,Finset.range_zero,Finset.sum_empty,prepend,
      zero_add,hc]
    have he := h.mean2
    unfold quadratic at he
    rw [integral_mul_const,integral_sub (h.moment (Or.inl rfl)).1 (integrable_const _),
      he,integral_const,probReal_univ,smul_eq_mul]
    ring
  | succ n ih =>
    rw [h.transfer (fun x => residual C (n+1) x * F x) ((residual_meas C (n+1)).mul hm)]
    by_cases hi : Integrable (fun p => residual C (n+1) (grow C r p) * F (grow C r p))
        (restartMeasure μ)
    · rw [restartMeasure,integral_prod _ hi]
      have hk (u : ℝ) : (∫ ω, residual C (n+1) (grow C r (u,ω)) *
          F (grow C r (u,ω)) ∂μ) = 0 := by
        let K := fun x : Path => F (grow C id (u,x))
        have hk : Measurable (fun x : Path => grow C id (u,x)) := by
          apply Measurable.of_eval
          rintro (_|i)
          · exact measurable_const (a := u*C)
          · exact measurable_const.mul (measurable_pi_apply i)
        have he : ∀ x y : Path, (∀ i < n, x i = y i) → K x = K y := by
          intro x y he
          apply hf
          rintro (_|i) hi
          · rfl
          · simp only [grow,prepend,id_eq,he i (by omega)]
        have hz := ih K (hm.comp hk) he
        rw [← mul_zero (u^2),← hz,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [h.sums (Or.inl rfl)] with ω hw
        rw [grow_residual _ _ _ hw,mul_assoc]
        rfl
      simp only [hk,integral_zero]
    · exact integral_undef hi

theorem retention (h : Restart μ G C r) (n : ℕ) :
    Predict.Forecast μ (MeasurableSpace.comap (keep n ∘ r) inferInstance)
      (quadratic r) (estimate C n ∘ r) := by
  let z := keep n ∘ r
  have hz : Measurable z := (keep_meas n).comp h.orig
  have hp : MemLp (fun ω => (prepend C (r ω) n)^2) 2 μ := by
    cases n with
    | zero => exact memLp_const (μ := μ) (C^2)
    | succ i =>
      refine MemLp.of_bound (((measurable_pi_apply i).comp h.orig).pow_const
        2).aestronglyMeasurable (C^2) ?_
      filter_upwards [h.bound] with ω hw
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hw i
  have hi : MemLp (estimate C n ∘ r) 2 μ := by
    simpa only [Function.comp_def,estimate,div_eq_mul_inv] using!
      (h.partial_L2 1 n).add (hp.mul_const (2:ℝ)⁻¹)
  refine ⟨hz.comap_le,h.quad_second.1,hi,?_,?_⟩
  · have he : estimate C n ∘ r = estimate C n ∘ z :=
      funext fun _ => (estimate_keep C n _).symm
    rw [he]
    exact ((estimate_meas C n).comp (comap_measurable z)).stronglyMeasurable
  · intro H hs _
    obtain ⟨F,hF,rfl⟩ := hs.exists_eq_measurable_comp
    refine h.centered n (F ∘ keep n) (hF.measurable.comp (keep_meas n)) ?_
    intro x y hh
    apply congrArg F
    funext i
    by_cases hi : i < n <;> simp [keep,hi,hh]

theorem retained_gain (h : Restart μ G C r) (hc : 0 < C) (n : ℕ) :
    Predict.gain μ (quadratic r) (estimate C n ∘ r) = 1 - 1/5^n := by
  have hv : ProbabilityTheory.variance (quadratic r) μ = C^4/4 := by
    rw [Predict.raw_variance (h.retention n).target,h.mean2]
    change (∫ ω, total 1 (r ω)^2 ∂μ) - _ = _
    rw [h.quad_second.2]
    ring
  have hr : Predict.risk μ (quadratic r) (estimate C n ∘ r) = C^4/(4*5^n) := h.loss n
  rw [Predict.gain,hv,hr]
  field_simp

/-- Substituting the finite estimate in a range-time forecast costs
exactly the computed risk increment. This statement requires the full
conditional-mean identity, but no conditional second moment. -/
theorem retained_risk (h : Restart μ G C r) {T : Ω → ℝ} {D : ℝ}
    (hf : Predict.Forecast μ G T (Predict.cert D (quadratic r))) (n : ℕ) :
    Predict.risk μ T (Predict.cert D (estimate C n ∘ r)) =
      Predict.risk μ T (Predict.cert D (quadratic r)) + C^4 / (36*5^n) := by
  have hm : StronglyMeasurable[G] (Predict.cert D (estimate C n ∘ r)) :=
    stronglyMeasurable_const.mul
      (stronglyMeasurable_const.add (((estimate_meas C n).comp h.meas).stronglyMeasurable))
  have hi : MemLp (Predict.cert D (estimate C n ∘ r)) 2 μ :=
    ((memLp_const (D^2)).add (h.retention n).pred).const_mul (1/3:ℝ)
  rw [hf.pythagoras hm hi]
  congr 1
  have he (ω : Ω) : (Predict.cert D (quadratic r) ω -
      Predict.cert D (estimate C n ∘ r) ω)^2 = residual C n (r ω)^2 / 9 := by
    simp only [Predict.cert,quadratic,Function.comp_apply,Turns.residual]
    ring
  unfold Predict.risk
  simp only [he]
  rw [integral_div,h.loss]
  ring

end Restart
assert_kernel_only Restart.loss
assert_kernel_only Restart.retention
assert_kernel_only Restart.retained_gain
assert_kernel_only Restart.retained_risk
end TetraStereo.Engine.RingSaddle.Clock
end
