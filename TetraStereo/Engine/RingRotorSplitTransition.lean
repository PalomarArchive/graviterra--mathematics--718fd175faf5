module

public import TetraStereo.Engine.RingRotorSplitPhysical
public import TetraStereo.Engine.RingRotorSplitPhases
public import TetraStereo.Engine.RingRotorSplitExitIID

@[expose] public section

/-! # The statistical phase transition for the forced position record

The uniform and almost sure distribution statements here concern the
squared score integral of the observed scalar trajectory conditional on
its schedule. At infinite length the definition is the increasing limit
of these finite integrals. No Brownian path or invariance principle is used.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Scheme
open MeasureTheory ProbabilityTheory Filter Real SplitExit
open scoped Topology

variable (M : Scheme) (q d : ℝ)

def prefixInfo (L : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  M.information ((word x n).map fun y => (exp y, (exp (-L))^2)) q d

def scheduleInfo (L : ℝ) (x : ℕ → ℝ) : Option ℕ → ℝ
  | none => ⨆ n, M.prefixInfo q d L x n
  | some n => M.prefixInfo q d L x n

theorem prefix_eq (L : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    M.prefixInfo q d L x n = finiteJ M.a L x n := by
  have he : exp (-(2*L)) = (exp (-L))^2 := by rw [sq, ← exp_add]; congr 1; ring
  rw [finiteJ, he, ← M.fixed q d (sq_nonneg _) _, List.map_map]
  rfl

theorem schedule_eq (L : ℝ) (x : ℕ → ℝ) (N : Option ℕ) :
    M.scheduleInfo q d L x N = record M.a L x N := by
  cases N with
  | none => exact congrArg iSup (funext (M.prefix_eq q d L x))
  | some n => exact M.prefix_eq q d L x n

theorem prefix_limit (L : ℝ) (x : ℕ → ℝ) :
    Tendsto (M.prefixInfo q d L x) atTop (𝓝 (M.scheduleInfo q d L x none)) := by
  rw [funext (M.prefix_eq q d L x), M.schedule_eq q d, record]
  exact tendsto_atTop_ciSup (finite_mono M.a L x) (finite_bounded M.a L x)


theorem transition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K : ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hb : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ) (ha : 0 ≤ M.a) :
    (∀ L : ℝ, exp 1 ≤ L → ∀ N, beyond ⌈L^3⌉₊ N → ∀ x,
      |μ.real {ω | log (M.scheduleInfo q d L (fun i => X i ω) N) / (2*L) ≤ x}
        - clip x| ≤ constant M.a K (variance (X 0) μ) * (log L / L)) ∧
    (∀ x : ℝ, Tendsto (fun L => μ.real
      {ω | log (M.scheduleInfo q d L (fun i => X i ω) none) / L ≤ x})
        atTop (𝓝 (clip (x/2)))) ∧
    (∀ c : ℝ, 1 < c → ∀ᵐ ω ∂μ, ∀ N : ℕ → Option ℕ,
      (∀ᶠ i in atTop, beyond (ticks c i) (N i)) → ∀ x : ℝ,
      Tendsto (average fun i => if log (M.scheduleInfo q d (scale c i) (fun j => X j ω)
          (N i)) / (2*scale c i) ≤ x then 1 else 0) atTop (𝓝 (clip x))) := by
  simp only [M.schedule_eq]
  exact precision_exponent hm hi hid hb hz hv ha

theorem crossover {R E : ℕ → ℝ} {u z : ℝ} (ha : 0 ≤ M.a)
    (hr : Tendsto (fun n : ℕ => (n:ℝ)*(R n-1)) atTop (𝓝 u))
    (he : Tendsto (fun n : ℕ => (n:ℝ)*(1+M.a)*E n) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ =>
      M.information ((List.replicate n (R n)).map (fun r => (r,E n ^ 2))) q d /
        ((n:ℝ)*(1+M.a)^2)) atTop (𝓝 (1/(Window.cothProduct (Window.width u z)-u))) := by
  simp only [M.fixed q d (sq_nonneg _)]
  exact Window.critical ha hr he

end TetraStereo.Engine.RingSaddle.Launch.Scheme
