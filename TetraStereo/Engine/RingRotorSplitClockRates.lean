module

public import TetraStereo.KernelOnly
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential modes of a range

At zero drift the reciprocals of the conditional exponential rates are
2 r² / (π k)². We append a zero mode at k = 0. The two sums are evaluated
using the ζ(2) and ζ(4) identities and absolute convergence of the double series.
-/
set_option autoImplicit false
noncomputable section
open Real
namespace TetraStereo.Engine.RingSaddle.Clock

def unitMode (k : ℕ) := 2/π^2 * (1/(k:ℝ)^2)

theorem unit_pos (k : ℕ) : 0 ≤ unitMode k := by unfold unitMode; positivity

theorem unit_sum : HasSum unitMode (1/3) := by
  have h := hasSum_zeta_two.mul_left (2/π^2)
  rw [show 2/π^2 * (π^2/6) = 1/3 by field_simp; ring] at h
  exact h

theorem unit_sq : HasSum (fun k => unitMode k ^ 2) (2/45) := by
  have h := hasSum_zeta_four.mul_left ((2/π^2)^2)
  convert h using 1
  · ext k
    rw [unitMode,mul_pow,div_pow 1,← pow_mul,one_pow]
  · field_simp
    ring

/-- One index per range, including the deterministic endpoint if needed. -/
def modes {ι : Type*} (r : ι → ℝ) (p : ι × ℕ) := r p.1 ^ 2 * unitMode p.2

theorem modes_pos {ι : Type*} (r : ι → ℝ) (p : ι × ℕ) : 0 ≤ modes r p :=
  mul_nonneg (sq_nonneg _) (unit_pos _)

theorem modes_sum {ι : Type*} {r : ι → ℝ} {x : ℝ}
    (h : HasSum (fun j => r j ^ 2) x) :
    HasSum (modes r) ((1/3)*x) := by
  rw [mul_comm]
  exact h.mul unit_sum (h.summable.mul_of_nonneg unit_sum.summable
    (fun _ => sq_nonneg _) unit_pos)

theorem modes_sq {ι : Type*} {r : ι → ℝ} {x : ℝ}
    (h : HasSum (fun j => r j ^ 4) x) :
    HasSum (fun i => modes r i ^ 2) ((2/45)*x) := by
  rw [mul_comm]
  have he := h.mul unit_sq (h.summable.mul_of_nonneg unit_sq.summable
    (fun j => by change 0 ≤ r j ^ 4; positivity)
    (fun _ => sq_nonneg _))
  convert he using 1
  ext i
  rw [modes,mul_pow,← pow_mul]

assert_kernel_only modes_sum
assert_kernel_only modes_sq
end TetraStereo.Engine.RingSaddle.Clock
end
