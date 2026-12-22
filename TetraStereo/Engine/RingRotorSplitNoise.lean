module

public import TetraStereo.KernelOnly
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Likelihood calculus for a scalar parameter and finite Gaussian baths. -/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

def tilt (d j s : ℝ) := ENNReal.ofReal (Real.exp (d*s - d^2*j/2))

@[fun_prop] theorem tilt_meas (d j : ℝ) : Measurable (tilt d j) := by
  unfold tilt
  fun_prop

abbrev normal := gaussianReal 0 1

theorem gaussian_shift (b : ℝ) :
    normal.map (fun x => b+x) = normal.withDensity (tilt b 1) := by
  unfold normal
  rw [gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF ..)
      (tilt_meas ..)]
  congr 1
  funext x
  simp only [Pi.mul_apply, tilt, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_assoc, ← Real.exp_add]
  congr 3
  ring

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

theorem map_density (μ : Measure A) {F : A → B} {f : B → ℝ≥0∞}
    (hF : Measurable F) (hf : Measurable f) :
    (μ.withDensity (fun x => f (F x))).map F = (μ.map F).withDensity f := by
  ext s hs
  rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
      setLIntegral_map hs hf hF]

theorem combine {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : A → A} {G : B → B} {s : A → ℝ} {t : B → ℝ} {u v i j d : ℝ}
    (hF : Measurable F) (hG : Measurable G) (hs : Measurable s) (ht : Measurable t)
    (h : μ.map F = μ.withDensity (fun x => tilt (u*d) i (s x)))
    (k : ν.map G = ν.withDensity (fun x => tilt (v*d) j (t x))) :
    (μ.prod ν).map (Prod.map F G) =
      (μ.prod ν).withDensity (fun x => tilt d (u^2*i+v^2*j) (u*s x.1 + v*t x.2)) := by
  rw [← Measure.map_prod_map μ ν hF hG, h, k,
      prod_withDensity (f := fun x => tilt (u*d) i (s x)) (g := fun x => tilt (v*d) j (t x))
        (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [tilt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring


theorem gaussian_combine {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : A → ℝ} {t : B → ℝ} {i j : ℝ}
    (hs : Measurable s) (ht : Measurable t) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (h : μ.map s = gaussianReal 0 i.toNNReal)
    (k : ν.map t = gaussianReal 0 j.toNNReal) (u v : ℝ) :
    (μ.prod ν).map (fun x => u*s x.1 + v*t x.2) =
      gaussianReal 0 (u^2*i + v^2*j).toNNReal := by
  let f := fun x : ℝ => u*x
  let g := fun x : ℝ => v*x
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have eq := Measure.map_prod_map μ ν (hf.comp hs) (hg.comp ht)
  rw [← Measure.map_map hf hs, ← Measure.map_map hg ht, h, k] at eq
  unfold f g at eq
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero] at eq
  have eq' := congrArg (Measure.map (fun x : ℝ × ℝ => x.1+x.2)) eq.symm
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at eq'
  refine eq'.trans (gaussianReal_conv_gaussianReal.trans ?_)
  rw [zero_add]
  congr 1
  apply NNReal.eq
  simp [hi, hj, show 0 ≤ u^2*i + v^2*j by positivity]

theorem score_deriv (j s d : ℝ) :
    HasDerivAt (fun b => Real.log (tilt b j s).toReal) (s-d*j) d := by
  simp only [tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  convert (((hasDerivAt_id' d).mul_const s).sub
    ((((hasDerivAt_id' d).pow 2).mul_const j).div_const 2)) using 1
  ring

theorem fisher {μ : Measure A} {s : A → ℝ} {j d : ℝ} (hs : Measurable s) (hj : 0 ≤ j)
    (h : μ.map s = gaussianReal (j*d) j.toNNReal) :
    ∫ x, (s x - d*j)^2 ∂μ = j := by
  have hv := variance_fun_id_gaussianReal (μ := j*d) (v := j.toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    Real.coe_toNNReal _ hj, ← h, integral_map hs.aemeasurable (by fun_prop)] at hv
  rwa [mul_comm d]

end TetraStereo.Engine.RingSaddle.Launch
