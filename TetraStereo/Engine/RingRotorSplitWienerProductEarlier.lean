module

public import TetraStereo.Engine.RingRotorSplitWienerProductBrownian
public import TetraStereo.Engine.RingRotorSplitPoissonBrownianEvents
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# A deterministic grid approaching the last turn from the left

At the random level of the highest turn the hit time is left continuous.
Eventually the grid point lies strictly between the first two turns.
The product at the approximating level then has exactly the same tail as
the full earlier-extremum product. Only its first factor needs a limit.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

/-- Each fixed row takes values in a countable subset of the valid levels. -/
def priorGrid (C : ℝ) (n j : ℕ) : ℝ :=
  let q := (j:ℝ)/n - 1/n
  if q ∈ Ioo 0 C then q else C/2

def turnCell (B : ℝ → Ω → ℝ) (C : ℝ) (n : ℕ) (ω : Ω) := ⌊(n:ℝ)*ranges B C ω 0⌋₊

def priorLevel (B : ℝ → Ω → ℝ) (C : ℝ) (n : ℕ) (ω : Ω) :=
  priorGrid C n (turnCell B C n ω)

theorem priorGrid_mem (hc : 0 < C) (n j : ℕ) : priorGrid C n j ∈ Ioo 0 C := by
  unfold priorGrid
  dsimp only
  split
  · assumption
  · exact ⟨half_pos hc,half_lt_self hc⟩

theorem Process.turnCell_seen (P : Process μ ℱ B) (hc : 0 < C) (n : ℕ) :
    Measurable[switchData B C] (turnCell B C n) := by
  have hr := (P.data_restart hc).meas
  let : MeasurableSpace Ω := switchData B C
  exact (measurable_const.mul ((measurable_pi_apply 0).comp hr)).nat_floor

omit m in
theorem priorLevel_left {ω : Ω} (hv : Turns.Valid C (ranges B C ω)) :
    Tendsto (fun n => priorLevel B C n ω) atTop (𝓝[<] (ranges B C ω 0)) := by
  have h := Switch.left_grid (hv.positive 0)
  refine h.congr' ?_
  filter_upwards [h.eventually (mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (hv.positive 0) hv.below))] with n hn
  exact (ite_eq_left hn).symm

theorem Process.prior_time (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => time B (priorLevel B C n ω) ω)
      atTop (𝓝 (earlier B C ω)) := by
  filter_upwards [P.path,(P.restart hc).valid hc,P.last_turn hc] with ω hp hv hh
  rw [earlier,hh.1]
  exact (hp.hit_left (hv.positive 0)).comp (priorLevel_left hv)

theorem tail_turns {f : ℝ → ℝ} {r : ℕ → ℝ} {q : ℝ} (hv : Turns.Valid C r)
    (he : range r = Extrema.turns f 0 C) (hq : q ∈ Ioo (r 1) (r 0)) :
    Extrema.turns f 0 q = range (fun j : ℕ => r (j+1)) := by
  ext x
  constructor
  · intro hx
    have hm : x ∈ range r := he.symm ▸ (show x ∈ Extrema.turns f 0 C from
      ⟨⟨hx.1.1,hx.1.2.trans (hq.2.trans hv.below)⟩,hx.2⟩)
    obtain ⟨(_|i),rfl⟩ := hm
    · exact False.elim (hq.2.asymm hx.1.2)
    · exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    have hm : r (i+1) ∈ Extrema.turns f 0 C := he ▸ mem_range_self _
    exact ⟨⟨hm.1.1,(hv.ordered.antitone (by omega : 1 ≤ i+1)).trans_lt hq.1⟩,hm.2⟩

theorem factor_continuous {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ContinuousAt (rangeFactor (√(2*s))) t := by
  have hk : 0 < √(2*s) := by positivity
  have h : ContinuousAt (fun x : ℝ => √(2*s)*x / sinh (√(2*s)*x)) t := by
    have hx := (sinh_pos_iff.mpr (mul_pos hk ht)).ne'
    have hz : Continuous (fun x : ℝ => √(2*s)*x) := continuous_const.mul continuous_id'
    exact hz.continuousAt.div (continuous_sinh.comp hz).continuousAt hx
  refine h.congr ?_
  filter_upwards [lt_mem_nhds ht] with x hx
  exact (rangeFactor_of_pos hk hx).symm

assert_kernel_only Process.prior_time
assert_kernel_only tail_turns
end TetraStereo.Engine.RingSaddle.Wiener
