module

public import TetraStereo.KernelOnly
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Singularity of Gaussian translations with unbounded shift energy

Test the translation against a finite weighted sum of coordinates. Its
variance equals its displacement, the squared shift length on those
coordinates. Integrating two squared residuals bounds the total mass of
any measure dominated by both laws. No enumeration of the indices is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetraStereo.Engine.RingSaddle.GaussianBound

/-- Two copies of a test separated by `s` cannot both have small squared
residuals on a common part of the two laws. -/
private theorem common_mass_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ κ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} (hT : Measurable T)
    (hκ : κ ≤ μ) (hκT : κ ≤ μ.map T) {X : Ω → ℝ}
    (hX : Measurable X) (h₂ : MemLp X 2 μ) {s : ℝ}
    (hs : ∀ x, X (T x) = s + X x) :
    κ.real Set.univ * (s ^ 2 / 2) ≤ variance X μ + variance X μ := by
  let : IsFiniteMeasure κ := isFiniteMeasure_of_le μ hκ
  let m := ∫ x, X x ∂μ
  let p := fun x => (X x - m) ^ 2
  let q := fun x => (X x - m - s) ^ 2
  have hp : Integrable p μ := (h₂.sub (memLp_const m)).integrable_sq
  have hqT : q ∘ T = p := by
    funext x
    simp only [Function.comp_apply, q, p, hs]
    ring
  have hqm : Measurable q := by unfold q; fun_prop
  have hq : Integrable q (μ.map T) := by
    rw [integrable_map_measure hqm.aestronglyMeasurable hT.aemeasurable, hqT]
    exact hp
  have he : (∫ x, q x ∂μ.map T) = ∫ x, p x ∂μ := by
    rw [integral_map hT.aemeasurable hqm.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x => congrFun hqT x)
  have hpκ := hp.mono_measure hκ
  have hqκ := hq.mono_measure hκT
  calc
    _ = ∫ _ : Ω, s ^ 2 / 2 ∂κ := by rw [integral_const, smul_eq_mul]
    _ ≤ ∫ x, p x + q x ∂κ := by
      apply integral_mono (integrable_const _) (hpκ.add hqκ)
      intro x
      change s ^ 2 / 2 ≤ (X x - m) ^ 2 + (X x - m - s) ^ 2
      linarith only [sq_nonneg (2 * (X x - m) - s)]
    _ = (∫ x, p x ∂κ) + ∫ x, q x ∂κ := integral_add hpκ hqκ
    _ ≤ (∫ x, p x ∂μ) + ∫ x, q x ∂μ.map T :=
      add_le_add (integral_mono_measure hκ (ae_of_all _ fun x => sq_nonneg (X x - m)) hp)
        (integral_mono_measure hκT (ae_of_all _ fun x => sq_nonneg (X x - m - s)) hq)
    _ = _ := by rw [he, variance_eq_integral hX.aemeasurable]

variable {ι : Type*}

/-- Every finite choice of coordinates bounds the mass common to the
original and translated standard Gaussian product laws. -/
theorem overlap_mul_energy_le (h : ι → ℝ) {κ : Measure (ι → ℝ)}
    (hκ : κ ≤ Measure.infinitePi (fun _ : ι => gaussianReal 0 1))
    (hκT : κ ≤ (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)).map (fun x => h + x))
    (I : Finset ι) :
    κ.real Set.univ * (∑ i ∈ I, h i ^ 2) ≤ 4 := by
  let ν := fun _ : ι => gaussianReal 0 1
  let μ := Measure.infinitePi ν
  let X := fun i (x : ι → ℝ) => h i * x i
  let S := fun x => ∑ i ∈ I, X i x
  let E := ∑ i ∈ I, h i ^ 2
  have hX (i : ι) : MemLp (X i) 2 μ := by
    have h₀ : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    exact (h₀.comp_measurePreserving (measurePreserving_eval_infinitePi ν i)).const_mul (h i)
  have hI : iIndepFun X μ :=
    iIndepFun_infinitePi (P := ν) (X := fun i (t : ℝ) => h i * t) (fun _ => by fun_prop)
  have hV : variance S μ = E := by
    have he : S = ∑ i ∈ I, X i := by ext x; simp only [S, Finset.sum_apply]
    rw [he, IndepFun.variance_sum (X := X) (s := I) (fun i _ => hX i)
      (fun _ _ _ _ hij => hI.indepFun hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : variance (fun x : ι → ℝ => x i) μ = 1 := by
      have ht := (measurePreserving_eval_infinitePi ν i).variance_fun_comp
        measurable_id.aemeasurable
      simpa only [ν, id_eq, variance_id_gaussianReal, NNReal.coe_one] using ht
    exact (variance_const_mul (h i) (fun x : ι → ℝ => x i) μ).trans
      (by rw [hv, mul_one])
  have hS : Measurable S :=
    Finset.measurable_fun_sum I (f := X) (fun i _ => by unfold X; fun_prop)
  have h₂ : MemLp S 2 μ := memLp_finsetSum I (f := X) (fun i _ => hX i)
  have hs (x : ι → ℝ) : S (h + x) = E + S x := by
    simp only [S, X, E, Pi.add_apply, mul_add, Finset.sum_add_distrib, sq]
  have hb := common_mass_variance (μ := μ) (measurable_const_add h) hκ hκT hS h₂ hs
  rw [hV] at hb
  change κ.real Set.univ * E ≤ 4
  by_cases hE : E = 0
  · rw [hE, mul_zero]
    norm_num
  have hpos : 0 < E := lt_of_le_of_ne (variance_nonneg S μ |>.trans_eq hV) (Ne.symm hE)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hb]

/-- A shift of unbounded squared length gives a mutually singular product law. -/
theorem singular (h : ι → ℝ) (hh : ¬ ∃ B : ℝ, ∀ I : Finset ι, ∑ i ∈ I, h i ^ 2 ≤ B) :
    (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)).map (fun x => h + x) ⟂ₘ
      Measure.infinitePi (fun _ : ι => gaussianReal 0 1) := by
  apply Measure.mutuallySingular_of_disjoint
  intro κ hκT hκ
  apply le_of_eq
  change κ = 0
  by_contra hne
  let : NeZero κ := ⟨hne⟩
  let : IsFiniteMeasure κ := isFiniteMeasure_of_le _ hκ
  exact hh ⟨4 / κ.real Set.univ, fun I =>
    (le_div_iff₀' measureReal_univ_pos).mpr (overlap_mul_energy_le h hκ hκT I)⟩

assert_kernel_only overlap_mul_energy_le
assert_kernel_only singular

end TetraStereo.Engine.RingSaddle.GaussianBound
