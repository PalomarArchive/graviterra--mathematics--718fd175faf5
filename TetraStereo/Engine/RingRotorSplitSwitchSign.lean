module

public import TetraStereo.Engine.RingRotorSplitSwitch
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The endpoint sign as an observable process

A left grid approximation gives joint measurability. Optional sampling for
the stopped position, applied on any past event, then determines the entire
conditional distribution of the next endpoint.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Switch
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Y W : ℝ → Ω → ℝ} {c d : ℝ}

theorem left_grid (hx : 0 < c) :
    Tendsto (fun n : ℕ => (⌊(n:ℝ)*c⌋₊ : ℝ)/n - 1/n) atTop (𝓝[<] c) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := ((tendsto_nat_floor_mul_div_atTop hx.le).comp
      tendsto_natCast_atTop_atTop).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Function.comp_def, sub_zero, mul_comm c] using h
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    change _ < c
    apply lt_of_lt_of_le (sub_lt_self _ (by positivity))
    rw [div_le_iff₀ hp, mul_comm c]
    exact Nat.floor_le (by positivity)

theorem joint (hm : ∀ x, Measurable (Y x))
    (hl : ∀ ω, ∀ x > 0, Tendsto (fun t => Y t ω) (𝓝[<] x) (𝓝 (Y x ω)))
    (hn : ∀ x ≤ 0, ∀ ω, Y x ω = -1) : Measurable (Function.uncurry Y) := by
  let grid (n : ℕ) (p : ℝ × Ω) : ℝ :=
    if 0 < p.1 then Y ((⌊(n:ℝ)*p.1⌋₊ : ℝ)/n - 1/n) p.2 else -1
  apply measurable_of_tendsto_metrizable (f := grid)
  · intro n
    have h : Measurable (fun p : ℕ × Ω => Y ((p.1:ℝ)/n - 1/n) p.2) :=
      measurable_from_prod_countable_right fun i => hm ((i:ℝ)/n - 1/n)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (h.comp (((measurable_const.mul measurable_fst).nat_floor).prodMk measurable_snd))
      measurable_const
  · rw [tendsto_pi_nhds]
    rintro ⟨x,ω⟩
    dsimp [grid,Function.uncurry]
    by_cases hx : 0 < x
    · simp only [ite_eq_left hx]
      exact (hl ω x hx).comp (left_grid hx)
    · simp [hx, hn x (le_of_not_gt hx) ω]

structure Signs (Y : ℝ → Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry Y)
  values : ∀ x ω, Y x ω = -1 ∨ Y x ω = 1

def conservation (Y W : ℝ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → ∀ᵐ ω ∂μ, y * Y y ω + (∫ z in x..y, Y z ω) =
    x * Y x ω + 2 * (W y ω - W x ω)

variable [IsFiniteMeasure μ]

theorem Signs.slice (h : Signs Y) (x : ℝ) : Measurable (Y x) :=
  h.meas.comp measurable_prodMk_left

theorem Signs.integrable (h : Signs Y) (x : ℝ) : Integrable (Y x) μ :=
  Integrable.of_bound (h.slice x).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
    rcases h.values x ω with h'|h' <;> simp [h'])

theorem Signs.mean (h : Signs Y) (hc : 0 < c) (hd : c ≤ d)
    (hb : conservation Y W μ) (hi : ∀ x > 0, Integrable (W x) μ)
    (hs : ∀ x ≥ c, (∫ ω, W x ω ∂μ) = ∫ ω, W c ω ∂μ) :
    d^2 * (∫ ω, Y d ω ∂μ) = c^2 * ∫ ω, Y c ω ∂μ := by
  have hp (x : ℝ) : Integrable (Function.uncurry Y)
      ((volume.restrict (uIoc c x)).prod μ) := by
    unfold uIoc
    apply Integrable.of_bound h.meas.aestronglyMeasurable 1
    apply Eventually.of_forall
    rintro ⟨z,ω⟩
    rcases h.values z ω with h'|h' <;> simp [h']
  apply volterra (f := fun x => ∫ ω, Y x ω ∂μ) hc hd
  · rw [intervalIntegrable_iff]
    exact (hp d).integral_prod_left
  intro x hx
  have hx' := hc.trans_le hx.1
  have hj : Integrable (fun ω => ∫ z in c..x, Y z ω) μ := by
    simp_rw [intervalIntegral.integral_of_le hx.1]
    have hv := hp x
    rw [uIoc_of_le hx.1] at hv
    exact hv.integral_prod_right
  rw [intervalIntegral_integral_swap (hp x), ← integral_const_mul,
    ← integral_add ((h.integrable x).const_mul _) hj,
    integral_congr_ae (hb c x hc hx.1),
    integral_add ((h.integrable c).const_mul _) (((hi x hx').sub' (hi c hc)).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (hi x hx') (hi c hc), hs x hx.1]
  ring

assert_kernel_only joint
assert_kernel_only Signs.mean
end TetraStereo.Engine.RingSaddle.Switch
