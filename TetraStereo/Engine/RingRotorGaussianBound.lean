module

public import TetraStereo.KernelOnly
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A dimension-independent bound for finite Gaussian translations

The square of the translated probability of an event is at most the original
probability times the exponential of the squared shift length. The argument
integrates a pointwise quadratic inequality for three Gaussian densities.
It avoids division by the event probability, including at probability zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetraStereo.Engine.RingSaddle.GaussianBound

variable {ι : Type*} [Fintype ι]

private abbrev base (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => (volume : Measure ℝ))

private abbrev law (h : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun i => gaussianReal (h i) 1)

private def density (h x : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal (h i) 1 (x i)

private theorem density_pos (h x : ι → ℝ) : 0 < density h x :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem density_integrable (h : ι → ℝ) : Integrable (density h) (base ι) :=
  Integrable.fintype_prod (f := fun i => gaussianPDFReal (h i) 1)
    (fun _ => integrable_gaussianPDFReal _ _)

/-- Identify the finite product density on measurable rectangles first. -/
private theorem law_real (h : ι → ℝ) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    (law h).real A = ∫ x in A, density h x ∂base ι := by
  let ν := (base ι).withDensity (fun x => ENNReal.ofReal (density h x))
  have hν {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
      ν S = ENNReal.ofReal (∫ x in S, density h x ∂base ι) := by
    unfold ν
    rw [withDensity_apply _ hS]
    exact (ofReal_integral_eq_lintegral_ofReal (density_integrable h).integrableOn
      (ae_of_all _ fun x => (density_pos h x).le)).symm
  have he : law h = ν := by
    refine Measure.pi_eq fun s hs => ?_
    rw [hν (MeasurableSet.univ_pi hs), base, Measure.restrict_pi_pi]
    unfold density
    rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (fun i => gaussianPDFReal (h i) 1)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg (gaussianPDFReal_nonneg (h i) 1))]
    exact Finset.prod_congr rfl fun i _ =>
      (gaussianReal_apply_eq_integral (h i) one_ne_zero (s i)).symm
  rw [measureReal_def, he, hν hA, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => (density_pos h x).le

private theorem scalar_sq (a x : ℝ) :
    gaussianPDFReal a 1 x ^ 2 =
      Real.exp (a ^ 2) * gaussianPDFReal 0 1 x * gaussianPDFReal (2*a) 1 x := by
  have he : Real.exp (-(x - a)^2 / 2) ^ 2 =
      Real.exp (a ^ 2) * Real.exp (-x ^ 2 / 2) * Real.exp (-(x - 2*a) ^ 2 / 2) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_pow, he]
  ring

private theorem density_sq (h x : ι → ℝ) :
    density h x ^ 2 = Real.exp (∑ i, h i ^ 2) * density 0 x *
      density (fun i => 2 * h i) x := by
  unfold density
  rw [← Finset.prod_pow, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => scalar_sq (h i) (x i)

private theorem quadratic (h x : ι → ℝ) (r s : ℝ) :
    2 * r * s * density h x ≤ r ^ 2 * density 0 x +
      s ^ 2 * Real.exp (∑ i, h i ^ 2) * density (fun i => 2 * h i) x := by
  apply le_of_mul_le_mul_left _ (density_pos 0 x)
  have he : s ^ 2 * density h x ^ 2 = s ^ 2 * (Real.exp (∑ i, h i ^ 2) * density 0 x *
      density (fun i => 2 * h i) x) := by rw [density_sq]
  linarith only [sq_nonneg (r * density 0 x - s * density h x), he]

/-- Gaussian likelihood bound in terms of the shifted product measure. -/
theorem mean_sq_le (h : ι → ℝ) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    ((Measure.pi (fun i => gaussianReal (h i) 1)).real A) ^ 2 ≤
      Real.exp (∑ i, h i ^ 2) * (Measure.pi (fun _ : ι => gaussianReal 0 1)).real A := by
  let C := Real.exp (∑ i, h i ^ 2)
  let p := (law h).real A
  let k := fun i => 2 * h i
  have hC : 0 < C := Real.exp_pos _
  have h₀ : Integrable (fun x => C ^ 2 * density 0 x) ((base ι).restrict A) :=
    ((density_integrable (0 : ι → ℝ)).const_mul _).integrableOn
  have h₁ : Integrable (fun x => 2 * C * p * density h x) ((base ι).restrict A) :=
    ((density_integrable h).const_mul _).integrableOn
  have h₂ : Integrable (fun x => p ^ 2 * C * density k x) ((base ι).restrict A) :=
    ((density_integrable k).const_mul _).integrableOn
  have hi := integral_mono h₁ (h₀.add h₂) (fun x => quadratic h x C p)
  simp only [Pi.add_apply] at hi
  rw [integral_add h₀ h₂, integral_const_mul, integral_const_mul, integral_const_mul,
    ← law_real h hA, ← law_real 0 hA, ← law_real k hA] at hi
  have hp : p ^ 2 * C * (law k).real A ≤ p ^ 2 * C * 1 :=
    mul_le_mul_of_nonneg_left measureReal_le_one (mul_nonneg (sq_nonneg p) hC.le)
  change 2 * C * p * p ≤ C ^ 2 * (law (0 : ι → ℝ)).real A + p ^ 2 * C * (law k).real A at hi
  change p ^ 2 ≤ C * (law (0 : ι → ℝ)).real A
  apply le_of_mul_le_mul_left _ hC
  linarith only [hi, hp]

private theorem translated_law (h : ι → ℝ) :
    (law (0 : ι → ℝ)).map (fun x => h + x) = law h := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have he : (fun x => h + x) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun y => h i + y) ⁻¹' s i) := by
    ext x
    simp [Pi.add_apply]
  rw [he, law, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  change gaussianReal 0 1 ((fun y => h i + y) ⁻¹' s i) = gaussianReal (h i) 1 (s i)
  have hm : Measurable (fun y : ℝ => h i + y) := by fun_prop
  rw [← Measure.map_apply hm (hs i),
    gaussianReal_map_const_add, zero_add]

/-- Exact translation form for the independent standard Gaussian law. -/
theorem translate_sq_le (h : ι → ℝ) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    ((Measure.pi (fun _ : ι => gaussianReal 0 1)).real ((fun x => h + x) ⁻¹' A)) ^ 2 ≤
      Real.exp (∑ i, h i ^ 2) * (Measure.pi (fun _ : ι => gaussianReal 0 1)).real A := by
  have hm : Measurable (fun x => h + x) := by fun_prop
  change ((law (0 : ι → ℝ)).real ((fun x => h + x) ⁻¹' A)) ^ 2 ≤ _
  rw [← map_measureReal_apply hm hA, translated_law]
  exact mean_sq_le h hA

assert_kernel_only mean_sq_le
assert_kernel_only translate_sq_le

end TetraStereo.Engine.RingSaddle.GaussianBound
