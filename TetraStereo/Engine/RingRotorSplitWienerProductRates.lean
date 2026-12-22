module

public import TetraStereo.Engine.RingRotorSplitWienerProduct

@[expose] public section

/-!
# From a square-summable sequence of ranges to the full clock product

By summing the double series of logarithms first within each range,
the result applies independently of how the ranges are enumerated.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Clock

variable {ι Ω : Type*} {r : ι → ℝ} {s : ℝ}

theorem range_sum (hr : Summable (fun i => r i ^ 2)) (hs : 0 < s) :
    HasSum (fun i => exponent (rangeModes (r i)) s) (exponent (modes r) s) := by
  have hm := (modes_sum hr.hasSum).summable
  have hl := (log_sum (modes_pos r) hm hs).hasSum
  apply hl.prod_fiberwise
  intro i
  exact (log_sum (rangeModes_pos (r i)) (rangeModes_sum (r i)) hs).hasSum

theorem lap_hasProd (hr : Summable (fun i => r i ^ 2)) (hs : 0 < s) :
    HasProd (fun i => rangeFactor (√(2*s)) (r i)) (lap (modes r) s) := by
  have hp := (range_sum hr hs).neg.rexp
  simp only [rangeFactor_eq hs,lap]
  exact hp

theorem rangeFactor_mem (hs : 0 < s) (x : ℝ) :
    0 < rangeFactor (√(2*s)) x ∧ rangeFactor (√(2*s)) x ≤ 1 := by
  rw [rangeFactor_eq hs]
  exact lap_range (rangeModes_pos _) hs

theorem rangeFactor_error (hs : 0 < s) (x : ℝ) :
    1 - rangeFactor (√(2*s)) x ≤ s * x^2 / 3 := by
  rw [rangeFactor_eq hs]
  have h := (slope_bounds (rangeModes_pos x) (rangeModes_sum x) hs).2
  have he : (∑' n, rangeModes x n) = x^2*(1/3) := (unit_sum.mul_left _).tsum_eq
  rw [he,slope,div_le_iff₀ hs] at h
  linarith

variable {x : Ω → ℕ → ℝ} {ω : Ω}

theorem lap_rates (hx : Summable (fun n => x ω n ^ 2)) (hs : 0 < s) (D : ℝ) :
    lap (rates D x ω) s =
      rangeFactor (√(2*s)) D * ∏' n, rangeFactor (√(2*s)) (x ω n) := by
  have h := lap_hasProd (prepend_sum D hx.hasSum).summable hs
  have ht := (lap_hasProd hx hs).multipliable.hasProd
  exact h.unique (HasProd.zero_mul (f := fun i =>
    rangeFactor (√(2*s)) (prepend D (x ω) i)) ht)

theorem tendsto_lap_rates (hx : Summable (fun n => x ω n ^ 2)) (hs : 0 < s) (D : ℝ) :
    Tendsto (fun m : ℕ => rangeFactor (√(2*s)) D *
      ∏ n ∈ Finset.range m, rangeFactor (√(2*s)) (x ω n)) atTop
      (𝓝 (lap (rates D x ω) s)) := by
  rw [lap_rates hx hs D]
  exact (lap_hasProd hx hs).multipliable.tendsto_prod_tprod_nat.const_mul _

assert_kernel_only lap_hasProd
assert_kernel_only lap_rates
assert_kernel_only tendsto_lap_rates
end TetraStereo.Engine.RingSaddle.Clock
