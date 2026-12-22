module

public import TetraStereo.Engine.RingRotorSplitSwitchCutLaw
public import TetraStereo.Engine.RingRotorSplitWienerProductCutoff
public import TetraStereo.Engine.RingRotorSplitPoissonBrownianEvents

@[expose] public section

/-! # Removing the cutoff in the conditional law of the completion time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

open Clock
variable [IsProbabilityMeasure μ]

omit m in
theorem discount_eq (B : ℝ → Ω → ℝ) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    discount B (√(2*s)) d = fun ω => exp (-(s*time B d ω)) := by
  funext ω
  unfold discount
  rw [sq_sqrt (by positivity)]
  congr 1
  ring

theorem Process.completion_cylinders (P : Process μ ℱ B) (hd : 0 < d) (s : ℝ) (hs : 0 < s) :
    CylinderLaw μ B d (fun ω => exp (-(s*time B d ω)))
      (fun ω => lap (rates d (ranges B d) ω) s) := by
  intro t ht y
  let c := fun n : ℕ => d / ((n:ℝ)+2)
  have hn (n : ℕ) : c n ∈ Ioo 0 d := by
    unfold c
    exact ⟨by positivity,div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hz : Tendsto c atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => (show (n:ℝ) ≤ (n:ℝ)+2 by linarith)) tendsto_natCast_atTop_atTop)
  have hk : 0 < √(2*s) := by positivity
  have hm (n : ℕ) := P.cut_meas (hn n).1 (hn n).2 hk
  have he := P.history_sub d _ (P.sign_sub d _ (cylinder_seen B ht y))

  have hl := moving_tests (A := fun _ => cylinder B t y) (fun _ => he) he (by simp)
    (X := fun n => cutWeight B (√(2*s)) (c n) d) (fun n => (hm n).1)
    (fun n => (hm n).2) (P.lap_cutoff hd hs hn hz)
  have hq : ∀ᶠ n in atTop, ∀ x ∈ t, x ∈ Icc (c n) d := by
    rw [eventually_all_finset]
    intro x hx
    exact (hz.eventually (gt_mem_nhds (ht x hx).1)).mono fun _ ha => ⟨ha.le,(ht x hx).2⟩
  rw [← discount_eq B d hs]
  exact tendsto_nhds_unique tendsto_const_nhds
    (hl.congr' (hq.mono fun n h => (P.cut_law (hn n).1 (hn n).2 hk t h y).symm))

theorem Process.completion_event (P : Process μ ℱ B) (hd : 0 < d) :
    EventLaw μ B d (time B d) d := by
  intro s hs
  apply P.of_cylinders hd _ _ (P.completion_cylinders hd s hs)
  · rw [← discount_eq B d hs]
    exact P.discount_int _ _
  · have hm := (lap_rates_meas d hs).comp (P.restart hd).orig
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    have ht := lap_range (modes_pos (prepend d (ranges B d ω))) hs
    exact (Real.norm_of_nonneg ht.1.le).trans_le ht.2

assert_kernel_only Process.completion_event
end TetraStereo.Engine.RingSaddle.Wiener
