module

public import TetraStereo.KernelOnly
public import Mathlib.Tactic.Module
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Position memory in a split thermostat

One half kick, half drift, thermostat, half drift and half kick. The noise
argument in step is a velocity increment. Positions include the initial
configuration only in the phase recursion. The observable record starts
one step later.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Bath

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b α : ℝ} {a : V → V}
  {x y : V × V}

def mid (b : ℝ) (a : V → V) (x : V × V) : V :=
  x.1 + b • (x.2 + b • a x.1)

def center (b α : ℝ) (a : V → V) (x : V × V) : V :=
  (1 + α) • mid b a x - α • x.1

def bend (b : ℝ) (a : V → V) (q : V) : V := (2:ℝ) • q + (2*b^2) • a q

def step (b α : ℝ) (a : V → V) (x : V × V) (η : V) : V × V :=
  let w := x.2 + b • a x.1
  let v := α • w + η
  let q := (x.1 + b • w) + b • v
  (q,v + b • a q)

theorem step_pos (η : V) :
    (step b α a x η).1 = center b α a x + b • η := by
  simp only [step,center,mid]
  module

theorem step_mid (η : V) :
    mid b a (step b α a x η) = bend b a (step b α a x η).1 - mid b a x := by
  simp only [step,mid,bend]
  module

/-- Invert the change of launch coordinates from center and midpoint. -/
def launch (b α : ℝ) (a : V → V) (m z : V) : V × V :=
  let q := α⁻¹ • ((1+α) • z - m)
  (q,b⁻¹ • (z-q) - b • a q)

theorem mid_launch (hb : b ≠ 0) (m z : V) :
    mid b a (launch b α a m z) = z := by
  simp [launch,mid,smul_inv_smul₀ hb]

theorem center_launch (hb : b ≠ 0) (ha : α ≠ 0) (m z : V) :
    center b α a (launch b α a m z) = m := by
  rw [center,mid_launch hb]
  simp [launch,smul_inv_smul₀ ha]

theorem launch_coords (hb : b ≠ 0) (ha : α ≠ 0) :
    launch b α a (center b α a x) (mid b a x) = x := by
  simp only [launch,center,sub_sub_cancel,inv_smul_smul₀ ha]
  simp [mid,inv_smul_smul₀ hb]

theorem recover (hb : b ≠ 0) (ha : α ≠ 0)
    (hm : center b α a x = center b α a y) (hz : mid b a x = mid b a y) : x = y := by
  conv_lhs => rw [← launch_coords (x := x) (a := a) hb ha,hm,hz]
  exact launch_coords hb ha

def phase (b α : ℝ) (a : V → V) (x : V × V) (η : ℕ → V) : ℕ → V × V
  | 0 => x
  | n + 1 => step b α a (phase b α a x η n) (η n)

def record (b α : ℝ) (a : V → V) (x : V × V) (η : ℕ → V) (n : ℕ) : V :=
  (phase b α a x η (n+1)).1

theorem first (η : ℕ → V) :
    record b α a x η 0 = center b α a x + b • η 0 := step_pos _

theorem second (η : ℕ → V) :
    record b α a x η 1 =
      (1+α) • (bend b a (record b α a x η 0) - mid b a x) -
        α • record b α a x η 0 + b • η 1 := by
  simp only [record,phase,step_pos,center,step_mid]

assert_kernel_only step_pos
assert_kernel_only step_mid
assert_kernel_only mid_launch
assert_kernel_only center_launch
assert_kernel_only launch_coords
assert_kernel_only recover
assert_kernel_only first
assert_kernel_only second

end TetraStereo.Engine.RingSaddle.Bath
end
