module

public import TetraStereo.KernelOnly
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A second displacement noise and a finite comparison for irregular drift ratios

The initial position is fixed. Velocities are in units of the thermostat noise.
Here e is the variance of the extra displacement divided by the square of
the second drift times the thermostat noise. All statements are deterministic.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Bridge

/-- Backward update of the minimum squared cost. -/
def step (a e r x : ℝ) : ℝ :=
  ((r + a)^2 + (r^2 + e * a^2) * x) / (1 + e + e * x)

/-- Cost of matching the next position with new velocity gap y. -/
def cost (a e r x d y : ℝ) : ℝ :=
  (y - a * d)^2 + (y + r * d)^2 / e + x * y^2

theorem step_minimum (a r d : ℝ) {e x : ℝ} (he : 0 < e) (hx : 0 ≤ x) :
    IsLeast (Set.range (cost a e r x d)) (step a e r x * d^2) := by
  let z := (e * a - r) * d / (1 + e + e * x)
  have hd : 0 < 1 + e + e * x := by positivity
  have hid (y : ℝ) : cost a e r x d y =
      step a e r x * d^2 + (1 + e + e * x) / e * (y - z)^2 := by
    unfold cost step z
    field_simp
    ring
  constructor
  · exact ⟨z, by rw [hid, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]⟩
  · rintro _ ⟨y,rfl⟩
    rw [hid]
    exact le_add_of_nonneg_right (by positivity)

/-- Limiting update without the auxiliary displacement. -/
theorem step_zero (a r x : ℝ) : step a 0 r x = (r + a)^2 + r^2 * x := by
  simp [step]

def info (a e : ℝ) : List ℝ → ℝ
  | [] => 0
  | r :: l => step a e r (info a e l)

/-- The comparison recurrence is a clipped random walk in log coordinates. -/
def barrier (e : ℝ) : List ℝ → ℝ
  | [] => 0
  | r :: l => max 1 (r^2 * min (barrier e l) (1 / e))

theorem info_nonneg (a : ℝ) {e : ℝ} (he : 0 ≤ e) (l : List ℝ) : 0 ≤ info a e l := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    rw [info, step]
    positivity

private theorem tail_lower (a r : ℝ) {e x : ℝ} (he : 0 < e) (hx : 0 ≤ x) :
    r^2 * x ≤ step a e r x * (1 + e * x) := by
  rw [step, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1 + e + e * x)]
  nlinarith only [sq_nonneg (r + a + e * a * x)]

private theorem base_lower (a r : ℝ) {e x C : ℝ} (he : 0 < e) (hx : 0 ≤ x)
    (hc : 1 ≤ C) (hg : 1 + e ≤ C * (r + a)^2) :
    1 ≤ C * step a e r x := by
  have hd : 0 < 1 + e + e * x := by positivity
  have hm : (1 + e) * (r^2 + e * a^2) ≥ e * (r + a)^2 := by
    nlinarith only [sq_nonneg (r - e * a)]
  have hn : e ≤ C * (r^2 + e * a^2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + e)
    nlinarith only [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ C),
      mul_le_mul_of_nonneg_left hg he.le]
  rw [step, ← mul_div_assoc, le_div_iff₀ hd]
  nlinarith only [hg, mul_le_mul_of_nonneg_right hn hx]

private theorem step_upper {a r e x : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (he : 0 < e) (hx : 0 ≤ x) :
    step a e r x ≤ (r + a)^2 + r^2 * min x (1 / e) := by
  have h (y : ℝ) := (step_minimum a r 1 he hx).2 (Set.mem_range_self y)
  rw [mul_min_of_nonneg _ _ (sq_nonneg r), min_def]
  split
  · have hy := h (-r)
    simp [cost] at hy
    nlinarith only [hy]
  · have hz := h 0
    simp only [cost, zero_sub, mul_one, neg_sq, zero_add, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at hz
    rw [← mul_div_assoc, mul_one]
    nlinarith [mul_nonneg ha hr]

/-- A uniform comparison for any finite clock. C is independent of its length. -/
theorem sandwich {a e C : ℝ} (ha : 0 ≤ a) (he : 0 < e) (hc : 1 ≤ C)
    (l : List ℝ) (h : ∀ r ∈ l, 0 ≤ r ∧ (r+a)^2 ≤ C ∧ 1+e ≤ C * (r+a)^2) :
    info a e l ≤ (l.length : ℝ) * C * barrier e l ∧
    barrier e l ≤ (l.length : ℝ) * C * info a e l := by
  induction l with
  | nil => simp [info,barrier]
  | cons r l ih =>
    obtain ⟨hr,hg,hc'⟩ := h r (by simp)
    obtain ⟨hu,hl⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have hx := info_nonneg a he.le l
    have ht := info_nonneg a he.le (r :: l)
    rw [info] at ht
    have hn : 1 ≤ ((l.length : ℝ) + 1) * C := by
      nlinarith [show (0:ℝ) ≤ l.length by positivity]
    have hp : 0 ≤ (l.length : ℝ) * C := by nlinarith [show (0:ℝ) ≤ l.length by positivity]
    rw [info,barrier,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor
    · cases l with
      | nil =>
        simpa [info,barrier,step,he.le,show 0 ≤ 1/e by positivity] using
          (show (r+a)^2 / (1+e) ≤ C from (div_le_iff₀ (by positivity)).mpr
            (by nlinarith))
      | cons s l =>
        generalize hL : s :: l = L at *
        have hnL : 1 ≤ (L.length : ℝ) * C := by
          rw [← hL,List.length_cons,Nat.cast_add,Nat.cast_one]
          nlinarith [show (0:ℝ) ≤ l.length by positivity]
        have hmin : min (info a e L) (1/e) ≤ (L.length : ℝ)*C * min (barrier e L) (1/e) := by
          rw [mul_min_of_nonneg _ _ hp]
          exact le_min ((min_le_left _ _).trans hu)
            ((min_le_right _ _).trans (le_mul_of_one_le_left (by positivity) hnL))
        let W := max 1 (r^2 * min (barrier e L) (1/e))
        have hw : 1 ≤ W := le_max_left _ _
        have hw' : r^2 * min (barrier e L) (1/e) ≤ W := le_max_right _ _
        apply (step_upper ha hr he hx).trans
        change _ ≤ _ * W
        nlinarith only [mul_le_mul_of_nonneg_left hmin (sq_nonneg r),
          mul_le_mul_of_nonneg_left hw' hp, mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ C), hg]
    · apply max_le
      · exact (base_lower a r he hx hc hc').trans
          (mul_le_mul_of_nonneg_right (by nlinarith) ht)
      · have hm := min_le_left (barrier e l) (1 / e)
        have hb : min (barrier e l) (1 / e) * e ≤ 1 :=
          (le_div_iff₀ he).mp (min_le_right _ _)
        have hk : min (barrier e l) (1 / e) * (1 + e * info a e l) ≤
            ((l.length : ℝ) + 1) * C * info a e l := by
          nlinarith only [hm,hl,mul_le_mul_of_nonneg_right hb hx,
            mul_le_mul_of_nonneg_right hc hx]
        apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + e * info a e l)
        nlinarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg r),
          mul_le_mul_of_nonneg_left (tail_lower a r he hx) (by linarith : 0 ≤
            ((l.length : ℝ) + 1) * C)]

assert_kernel_only step_minimum
assert_kernel_only step_zero
assert_kernel_only info_nonneg
assert_kernel_only sandwich

end TetraStereo.Engine.RingSaddle.Bridge
end
