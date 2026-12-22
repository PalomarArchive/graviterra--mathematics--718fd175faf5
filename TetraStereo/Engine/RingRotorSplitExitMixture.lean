module

public import TetraStereo.Engine.RingRotorSplitExitTransition

@[expose] public section

/-!
# Joint survival converges to the specified two-atom mixture

The endpoint measures and the continuous restriction are explicit. The
outer integral is with respect to the uniform first coordinate.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

def conditionalLaw (c u : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1-u)/c) • Measure.dirac (u/c) +
    volume.restrict (Ioo (u/c) (1-(1-u)/c)) +
    ENNReal.ofReal (u/c) • Measure.dirac (1-(1-u)/c)

variable {c x y u : ℝ}

theorem conditional_probability (hc : 1 < c) (hu : u ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (conditionalLaw c u) := by
  have hp := zero_lt_one.trans hc
  have ha := div_nonneg (sub_nonneg.mpr hu.2) hp.le
  have hb := div_nonneg hu.1 hp.le
  have hd : 0 ≤ 1-(1-u)/c-u/c := by field_simp; linarith
  constructor
  simp only [conditionalLaw,add_apply,smul_apply,smul_eq_mul,
    measure_univ,mul_one,Measure.restrict_apply_univ,Real.volume_Ioo]
  rw [← ENNReal.ofReal_add ha hd, ← ENNReal.ofReal_add (add_nonneg ha hd) hb,
    show (1-u)/c + (1-(1-u)/c-u/c) + u/c = 1 by ring, ENNReal.ofReal_one]

private theorem dirac_tail (u y : ℝ) :
    (Measure.dirac u).real (Ioi y) = if y < u then 1 else 0 := by
  rw [measureReal_def,Measure.dirac_apply' _ measurableSet_Ioi]
  by_cases h : y < u <;> simp [h]

theorem conditional_tail (hc : 1 < c) (hu : u ∈ Icc (0:ℝ) 1) (y : ℝ) :
    (conditionalLaw c u).real (Ioi y) = transition c u y := by
  have hp := zero_lt_one.trans hc
  have ha := div_nonneg (sub_nonneg.mpr hu.2) hp.le
  have hb := div_nonneg hu.1 hp.le
  let := conditional_probability hc hu
  have hn := measure_ne_top (conditionalLaw c u) (Ioi y)
  unfold conditionalLaw at hn
  rw [add_apply,ENNReal.add_ne_top] at hn
  have hf := hn.1
  rw [add_apply,ENNReal.add_ne_top] at hf
  have right_cut (b e : ℝ) : Ioi y ∩ Ioo b e = Ioo (max y b) e := by
    ext z
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo, max_lt_iff, and_assoc]
  unfold conditionalLaw transition
  rw [measureReal_add_apply hn.1 hn.2,measureReal_add_apply hf.1 hf.2,
    measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply measurableSet_Ioi,right_cut,Real.volume_real_Ioo,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,dirac_tail,dirac_tail,
    max_comm y (u/c),max_comm _ 0]
  split_ifs <;> ring

theorem disintegration (hc : 1 < c) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ u in Ioc x 1, (conditionalLaw c u).real (Ioi y)) = survival c x y := by
  rw [← transition_integral hc hx hy,intervalIntegral.integral_of_le hx.2]
  exact setIntegral_congr_fun measurableSet_Ioc (fun u hu =>
    conditional_tail hc ⟨hx.1.trans hu.1.le,hu.2⟩ y)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K a : ℝ}

/-- Joint upper-rectangle formulation of the two-scale law. The explicit
conditional probability is valid on the entire unit interval. -/
theorem two_scale_exponents (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hb : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ) (ha : 0 ≤ a) (hc : 1 < c)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    let limit := ∫ u in Ioc x 1, (conditionalLaw c u).real (Ioi y)
    Tendsto (fun L => joint μ X a L (c*L) none x y) atTop (𝓝 limit) ∧
    ∀ m : ℝ → ℕ, Tendsto (fun L => (m L:ℝ)/L^2) atTop atTop →
      Tendsto (fun L => joint μ X a L (c*L) (some (m L)) x y) atTop (𝓝 limit) := by
  have H := of_iid hm hi hid hb hz hv
  rw [disintegration hc hx hy]
  exact ⟨H.two_infinite ha hc hx hy,fun _ ht => H.two_finite ha hc ht hx hy⟩

assert_kernel_only conditional_probability
assert_kernel_only disintegration
assert_kernel_only two_scale_exponents
end TetraStereo.Engine.RingSaddle.SplitExit
