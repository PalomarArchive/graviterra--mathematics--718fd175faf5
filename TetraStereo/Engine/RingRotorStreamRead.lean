module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorInnovation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

/-!
# Simultaneous recovery of an arbitrary amplitude along a visible channel
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.GaussianBound

open MeasureTheory ProbabilityTheory


open Filter Finset
open scoped Topology
variable {ι : Type*} (j : ℕ → ι) (h : ℕ → ℝ)

def energy (n : ℕ) : ℝ := ∑ k ∈ range n, h k ^ 2
def score (n : ℕ) (w : ι → ℝ) : ℝ :=
  ∑ k ∈ range n, ((energy h n)⁻¹ * h k) * w (j k)

theorem score_moments (hj : Function.Injective j) (n : ℕ) :
    MemLp (score j h n) 2 (white ι) ∧ variance (score j h n) (white ι) = (energy h n)⁻¹ := by
  let ν := fun _ : ι => gaussianReal 0 1
  let X := fun k (x : ι → ℝ) => ((energy h n)⁻¹ * h k) * x (j k)
  have hX (k : ℕ) : MemLp (X k) 2 (white ι) := by
    have h₀ : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    exact (h₀.comp_measurePreserving (measurePreserving_eval_infinitePi ν (j k))).const_mul _
  have h0 : iIndepFun (fun i (x : ι → ℝ) => x i) (white ι) :=
    iIndepFun_infinitePi (P := ν) (X := fun _ (t : ℝ) => t) (fun _ => measurable_id)
  have hi : iIndepFun X (white ι) :=
    (h0.precomp hj).comp (fun k t => ((energy h n)⁻¹ * h k) * t) (fun _ => by fun_prop)

  refine ⟨memLp_finsetSum (range n) (f := X) (fun k _ => hX k), ?_⟩
  have he : score j h n = ∑ k ∈ range n, X k := by ext x; simp [score, X]
  rw [he, IndepFun.variance_sum (X := X) (s := range n) (fun k _ => hX k)
    (fun _ _ _ _ hij => hi.indepFun hij)]
  calc
    _ = ∑ k ∈ range n, (energy h n)⁻¹ ^ 2 * h k ^ 2 := by
      refine sum_congr rfl fun k _ => ?_
      have hv : variance (fun x : ι → ℝ => x (j k)) (white ι) = 1 := by
        have ht := (measurePreserving_eval_infinitePi ν (j k)).variance_fun_comp
          measurable_id.aemeasurable
        simpa only [ν, white, id_eq, variance_id_gaussianReal, NNReal.coe_one] using ht
      unfold X
      rw [variance_const_mul, hv, mul_one, mul_pow]
    _ = _ := by
      rw [← Finset.mul_sum]
      change (energy h n)⁻¹ ^ 2 * energy h n = _
      by_cases hp : energy h n = 0
      · simp [hp]
      field_simp

def centered (n : ℕ) (w : ι → ℝ) : ℝ :=
  score j h n w - ∫ z, score j h n z ∂white ι

lemma high_energy (hd : ¬ Summable fun n => h n ^ 2) :
    Tendsto (energy h) atTop atTop :=
  not_not.mp (mt (summable_iff_not_tendsto_nat_atTop_of_nonneg (fun n => sq_nonneg (h n))).mpr hd)


lemma centered_tendsto (hj : Function.Injective j) (hd : ¬ Summable fun n => h n ^ 2) :
    TendstoInMeasure (white ι) (centered j h) atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have ht : Tendsto (fun n => (energy h n)⁻¹ / ε ^ 2) atTop (𝓝 0) := by
    simpa using ((high_energy h hd).inv_tendsto_atTop.div_const (ε ^ 2))
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => zero_le) fun n => ?_
  obtain ⟨hX,hv⟩ := score_moments j h hj n
  simp only [Real.dist_eq, sub_zero, centered]
  simpa only [hv] using meas_ge_le_variance_div_sq hX hε

assert_kernel_only score_moments
assert_kernel_only high_energy
assert_kernel_only centered_tendsto

end TetraStereo.Engine.RingSaddle.GaussianBound
end
