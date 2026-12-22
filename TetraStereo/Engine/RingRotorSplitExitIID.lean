module

public import TetraStereo.Engine.RingRotorSplitExitEmpirical
public import TetraStereo.Engine.RingRotorSplitExitComparison
public import Mathlib.Probability.IdentDistrib

@[expose] public section

/-!
# Random precision exponent under the iid assumptions

The general estimates need only independent increments, zero means and a
uniform lower bound on the second moments. Here we specialize directly to
one centered bounded law of positive variance.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K v a : ℝ}

theorem of_iid (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hb : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ) :
    Clock μ X K (variance (X 0) μ) := by
  obtain ⟨ω,hw⟩ := hb.exists
  refine ⟨hm,hi,?_,fun i => (hid i).integral_eq.trans hz,?_,hv,(abs_nonneg _).trans hw⟩
  · intro i
    exact (hid i).symm.ae_snd (p := fun t => |t| ≤ K)
      (measurableSet_le continuous_abs.measurable measurable_const) hb
  · intro i
    rw [← (hid i).variance_eq, variance_eq_integral (hm i).aemeasurable,
      (hid i).integral_eq,hz]
    simp

/-- Almost sure unboundedness of the underlying walk, including nonsymmetric
increments. Staying below a fixed ceiling would force all large exits down. -/
theorem Clock.unbounded (H : Clock μ X K v) :
    ∀ᵐ ω ∂μ, ∀ b : ℝ, ∃ n, b < walk (fun j => X j ω) n := by
  have hc : (1:ℝ) < 2 := by norm_num
  have hr : (1/2:ℝ) ∈ Icc 0 1 := by norm_num
  filter_upwards [H.early hc hr,H.low_limit hc hr] with ω he ht
  intro b
  by_contra! hb
  have hall : ∀ᶠ i in atTop, low X 2 (1/2) ω i = 1 := by
    filter_upwards [he,(scale_top hc).eventually (eventually_gt_atTop (2*b))] with i hi hb'
    obtain ⟨k,_,hk,_,_⟩ := first (fun j => X j ω) (scale 2 i)
      ((1/2)*scale 2 i) (ticks 2 i)
    have hu : stopped X (scale 2 i) ((1/2)*scale 2 i) (ticks 2 i) ω <
        (1/2)*scale 2 i := hk.trans_lt (by linarith only [hb k,hb'])
    unfold low
    exact ite_eq_left (lt_of_not_ge (fun h => hi ⟨h,hu⟩))
  have hlim : Tendsto (low X 2 (1/2) ω) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hall.mono (fun _ h => h.symm))
  have hfalse := tendsto_nhds_unique ht (cesaro hlim)
  norm_num at hfalse

/-- The exponent on the log(1/epsilon) scale has limiting cdf clip(x/2). -/
theorem Clock.twice (H : Clock μ X K v) (ha : 0 ≤ a) (x : ℝ) :
    Tendsto (fun L => μ.real {ω | log (record a L (fun i => X i ω) none) / L ≤ x})
      atTop (𝓝 (clip (x/2))) := by
  have ht := H.uniform_limit ha (N := fun _ => none)
    (Eventually.of_forall (fun _ => trivial)) (x/2)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  unfold cdf exponent
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [div_le_iff₀ (by positivity : 0 < 2*L),div_le_iff₀ hL]
  ring_nf

/-- The two conclusions of the random precision exponent theorem. Convergence
in law is stated in the equivalent continuous limiting cdf formulation.
The probability-one assertion allows a schedule-dependent choice of lengths. -/
theorem precision_exponent (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hb : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ) (ha : 0 ≤ a) :
    (∀ L : ℝ, exp 1 ≤ L → ∀ N, beyond ⌈L^3⌉₊ N → ∀ x,
      |cdf μ X a L N x - clip x| ≤ constant a K (variance (X 0) μ) * (log L / L)) ∧
    (∀ x : ℝ, Tendsto (fun L => μ.real
      {ω | log (record a L (fun i => X i ω) none) / L ≤ x}) atTop (𝓝 (clip (x/2)))) ∧
    (∀ c : ℝ, 1 < c → ∀ᵐ ω ∂μ, ∀ N : ℕ → Option ℕ,
      (∀ᶠ i in atTop, beyond (ticks c i) (N i)) → ∀ x : ℝ,
      Tendsto (average (reading a c (fun j => X j ω) N x)) atTop (𝓝 (clip x))) := by
  have H := of_iid hm hi hid hb hz hv
  refine ⟨fun _ hL _ hn => H.uniform_rate ha hL hn,H.twice ha,?_⟩
  intro c hc
  filter_upwards [H.empirical hc] with ω hw using hw a ha

assert_kernel_only of_iid
assert_kernel_only Clock.unbounded
assert_kernel_only Clock.twice
assert_kernel_only precision_exponent
end TetraStereo.Engine.RingSaddle.SplitExit
