module

public import TetraStereo.KernelOnly
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Continuous-time stopping on a finite grid

Time is real and nonnegative. An event D records the paths on which the
stop is finite. The real value of τ off D does not affect any truncation.
All information about the stop is obtained from its observed sublevel sets.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m}
  {τ : Ω → ℝ} {D E : Set Ω} {T : ℝ}

def reached (τ : Ω → ℝ) (D : Set Ω) (t : ℝ) := D ∩ {ω | τ ω ≤ t}

structure Stop (ℱ : Filtration ℝ m) (τ : Ω → ℝ) (D : Set Ω) : Prop where
  nonnegative : ∀ ω ∈ D, 0 ≤ τ ω
  visible : ∀ t, 0 ≤ t → MeasurableSet[ℱ t] (reached τ D t)

def Known (ℱ : Filtration ℝ m) (τ : Ω → ℝ) (D E : Set Ω) :=
  ∀ t, 0 ≤ t → MeasurableSet[ℱ t] (reached τ D t ∩ E)

def cap (τ : Ω → ℝ) (D : Set Ω) (T : ℝ) (ω : Ω) :=
  if ω ∈ reached τ D T then τ ω else T

omit m in
theorem reached_mono {s t : ℝ} (h : s ≤ t) : reached τ D s ⊆ reached τ D t :=
  fun _ hw => ⟨hw.1,le_trans hw.2 h⟩

theorem Stop.cap_mem (h : Stop ℱ τ D) (hT : 0 ≤ T) (ω : Ω) :
    cap τ D T ω ∈ Icc (0:ℝ) T := by
  unfold cap
  split
  · next hw => exact ⟨h.nonnegative ω hw.1,hw.2⟩
  · exact ⟨hT,le_rfl⟩

omit m in
theorem cap_le {s t : ℝ} (h : s ≤ t) (ω : Ω) : cap τ D s ω ≤ cap τ D t ω := by
  by_cases hw : ω ∈ reached τ D s
  · simp [cap,hw,reached_mono h hw]
  by_cases hv : ω ∈ reached τ D t
  · have hh : s < τ ω := lt_of_not_ge (fun hs => hw ⟨hv.1,hs⟩)
    simpa [cap,hw,hv] using hh.le
  · simpa [cap,hw,hv] using h

def mesh (T : ℝ) (n : ℕ) := T/((n:ℝ)+1)
def tick (T : ℝ) (n i : ℕ) := (i:ℝ)*mesh T n

theorem tick_zero (T : ℝ) (n : ℕ) : tick T n 0 = 0 := by simp [tick]

theorem tick_step (T : ℝ) (n i : ℕ) :
    tick T n (i+1) = tick T n i + mesh T n := by simp [tick,add_mul]

theorem tick_last (T : ℝ) (n : ℕ) : tick T n (n+1) = T := by
  simp only [tick,mesh,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel₀ _ (by positivity)

theorem tick_nonneg (hT : 0 ≤ T) (n i : ℕ) : 0 ≤ tick T n i := by
  unfold tick mesh
  positivity

theorem tick_mono (hT : 0 ≤ T) (n : ℕ) : Monotone (tick T n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by unfold mesh; positivity)

def rounded (τ : Ω → ℝ) (D : Set Ω) (T : ℝ) (n : ℕ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | i+1, ω => if ω ∈ reached τ D (tick T n i) then rounded τ D T n i ω else tick T n (i+1)

theorem Stop.rounded_le (h : Stop ℱ τ D) (hT : 0 ≤ T) (n i : ℕ) (ω : Ω) :
    cap τ D (tick T n i) ω ≤ rounded τ D T n i ω ∧
      rounded τ D T n i ω ≤ cap τ D (tick T n i) ω + mesh T n := by
  have hm : 0 ≤ mesh T n := by unfold mesh; positivity
  induction i with
  | zero =>
    rw [rounded,tick_zero]
    have hc := h.cap_mem (le_refl 0) ω
    exact ⟨hc.2,add_nonneg hc.1 hm⟩
  | succ i ih =>
    have ht := tick_mono hT n (Nat.le_succ i)
    rw [rounded]
    split
    · next hw => simpa only [cap,ite_eq_left hw,ite_eq_left (reached_mono ht hw)] using ih
    · next hw =>
      refine ⟨(h.cap_mem (tick_nonneg hT _ _) ω).2,?_⟩
      have hh := cap_le (τ := τ) (D := D) ht ω
      rw [show cap τ D (tick T n i) ω = tick T n i from ite_eq_right hw] at hh
      exact (tick_step T n i).le.trans (add_le_add_left hh _)

theorem Stop.rounded_tendsto (h : Stop ℱ τ D) (hT : 0 ≤ T) (ω : Ω) :
    Tendsto (fun n => rounded τ D T n (n+1) ω) atTop (𝓝 (cap τ D T ω)) := by
  have hm : Tendsto (mesh T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb (n : ℕ) := h.rounded_le hT n (n+1) ω
  simp only [tick_last] at hb
  have ht := (tendsto_const_nhds (x := cap τ D T ω)).add hm
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (hb n).1) (fun n => (hb n).2)

theorem Stop.sample (h : Stop ℱ τ D) (hT : 0 ≤ T) {M : ℝ → Ω → ℝ}
    (ha : ∀ t, 0 ≤ t → Measurable[ℱ t] (M t)) (hc : ∀ ω, Continuous (fun t => M t ω)) :
    Measurable[ℱ T] (fun ω => M (cap τ D T ω) ω) := by
  have hg (n i : ℕ) : Measurable[ℱ (tick T n i)] (fun ω => M (rounded τ D T n i ω) ω) := by
    induction i with
    | zero => rw [tick_zero]; exact ha 0 le_rfl
    | succ i ih =>
      have ht := ℱ.mono (tick_mono hT n (Nat.le_succ i))
      have he : (fun ω => M (rounded τ D T n (i+1) ω) ω) =
          (fun ω => if ω ∈ reached τ D (tick T n i) then M (rounded τ D T n i ω) ω
            else M (tick T n (i+1)) ω) := by
        funext ω
        rw [rounded]
        split <;> rfl
      rw [he]
      exact Measurable.ite (ht _ (h.visible _ (tick_nonneg hT n i)))
        (ih.mono ht le_rfl) (ha _ (tick_nonneg hT n (i+1)))
  have hh (n : ℕ) : Measurable[ℱ T] (fun ω => M (rounded τ D T n (n+1) ω) ω) := by
    have hg1 := hg n (n+1)
    rw [tick_last] at hg1
    exact hg1
  have hl : Tendsto (fun n ω => M (rounded τ D T n (n+1) ω) ω) atTop
      (𝓝 (fun ω => M (cap τ D T ω) ω)) :=
    tendsto_pi_nhds.mpr fun ω => ((hc ω).tendsto _).comp (h.rounded_tendsto hT ω)
  let : MeasurableSpace Ω := ℱ T
  exact measurable_of_tendsto_metrizable hh hl

assert_kernel_only Stop.sample
end TetraStereo.Engine.RingSaddle.Wiener
