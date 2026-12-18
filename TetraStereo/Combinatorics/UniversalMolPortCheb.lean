module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rational Chebyshev recurrence

Update both components together. The preserved quadratic form proves
the closed-interval bound including the two endpoints without division
by an expression that could vanish there.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

def chebPair : ℕ → ℚ → ℚ × ℚ
  | 0, _ => (1,0)
  | n+1, x =>
    let v := chebPair n x
    (x * v.1 - (1-x^2) * v.2, v.1 + x * v.2)

def cheb (n : ℕ) (x : ℚ) : ℚ := (chebPair n x).1

@[simp] theorem cheb_zero (x : ℚ) : cheb 0 x = 1 := rfl

@[simp] theorem cheb_one (x : ℚ) : cheb 1 x = x := by simp [cheb,chebPair]

theorem cheb_step (n : ℕ) (x : ℚ) :
    cheb (n+2) x = 2*x*cheb (n+1) x - cheb n x := by
  simp only [cheb,chebPair]
  ring

private theorem conserved (n : ℕ) (x : ℚ) :
    (chebPair n x).1^2 + (1-x^2)*(chebPair n x).2^2 = 1 := by
  induction n with
  | zero => simp [chebPair]
  | succ n ih =>
    rw [chebPair]
    exact Eq.trans (by ring) ih

theorem cheb_bounds (n : ℕ) (x : ℚ) (lo : -1 ≤ x) (hi : x ≤ 1) :
    -1 ≤ cheb n x ∧ cheb n x ≤ 1 := by
  have nn : 0 ≤ 1-x^2 := by nlinarith only [lo,hi]
  have h : cheb n x ^ 2 ≤ 1 := by
    rw [← conserved n x]
    exact le_add_of_nonneg_right (mul_nonneg nn (sq_nonneg _))
  constructor <;> nlinarith only [h]

theorem cheb_large (n : ℕ) (x : ℚ) (hx : 1 ≤ x) : 1 ≤ cheb n x := by
  suffices 1 ≤ cheb n x ∧ cheb n x ≤ cheb (n+1) x from this.1
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have pos := ih.1.trans ih.2
    refine ⟨pos,?_⟩
    rw [cheb_step]
    linarith only [ih.2,mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans pos)]

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
