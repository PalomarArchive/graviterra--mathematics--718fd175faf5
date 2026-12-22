module

public import TetraStereo.Engine.RingRotorSplitSwitchPartition
public import TetraStereo.Engine.RingRotorSplitPoissonMeshLimit
public import TetraStereo.Engine.RingRotorSplitExtremaApprox
public import TetraStereo.Engine.RingRotorSplitExtremaCylinder

@[expose] public section

/-! # Passing from a finite likelihood to the turns on a positive range interval -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

variable [IsProbabilityMeasure μ]

def cutWeight (B : ℝ → Ω → ℝ) (k c d : ℝ) (ω : Ω) :=
  (∏ᶠ t ∈ Extrema.turns (track B ω) c d, GridWeight.factor k t) *
    (GridWeight.factor k d / GridWeight.factor k c) * initialWeight k c

def estimate (B : ℝ → Ω → ℝ) (k c d : ℝ) (n : ℕ) :=
  gridEstimate B k (GridWeight.grid c d n) (n+1)

omit m in
theorem estimate_bound (hc : 0 < c) (hd : c < d) (hk : 0 < k)
    (B : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : ‖estimate B k c d n ω‖ ≤ 1 :=
  grid_bound (strictMono_nat_of_lt_succ (GridWeight.grid_lt hd n)) (by simpa) hk B _ ω

theorem Process.estimate_limit (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) (hk : 0 < k) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => estimate B k c d n ω) atTop (𝓝 (cutWeight B k c d ω)) := by
  filter_upwards [P.path] with ω hw
  have ht := (GridWeight.grid_limit hw hk hc hd).const_mul (initialWeight k c)
  unfold estimate gridEstimate
  simp only [GridWeight.grid_zero]
  unfold cutWeight
  rw [mul_comm _ (initialWeight _ _),mul_comm _ (GridWeight.factor _ _ / _)]
  exact ht

theorem Process.cut_meas (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) (hk : 0 < k) :
    AEMeasurable (cutWeight B k c d) μ ∧ ∀ᵐ ω ∂μ, ‖cutWeight B k c d ω‖ ≤ 1 := by
  have ht := P.estimate_limit hc hd hk
  refine ⟨aemeasurable_of_tendsto_metrizable_ae'
    (fun _ => (P.grid_meas _ _ _).aemeasurable) ht,?_⟩
  filter_upwards [ht] with ω hw
  exact le_of_tendsto hw.norm (Eventually.of_forall fun n => estimate_bound hc hd hk B n ω)

theorem moving_tests {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (he : MeasurableSet E)
    (ha : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ E)
    (hx : ∀ n, AEMeasurable (X n) μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ 1)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω in A n, X n ω ∂μ) atTop (𝓝 (∫ ω in E, Y ω ∂μ)) := by
  simp_rw [← integral_indicator (hm _),← integral_indicator he]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => ((hx n).indicator (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hb n] with ω hw
    by_cases h : ω ∈ A n
    · rw [indicator_of_mem h]; exact hw
    · simp [h]
  · filter_upwards [ht,ha] with ω hw hv
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      exact hw.congr' (hv.mono fun n hh => (indicator_of_mem (hh.mpr h) _).symm)
    · rw [indicator_of_notMem h]
      exact tendsto_const_nhds.congr' (hv.mono fun n hh =>
        (indicator_of_notMem (mt hh.mp h) _).symm)

assert_kernel_only Process.cut_meas
end TetraStereo.Engine.RingSaddle.Wiener
