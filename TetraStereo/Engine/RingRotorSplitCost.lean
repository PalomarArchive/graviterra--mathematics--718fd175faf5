module

public import TetraStereo.Engine.RingRotorSplitLimit
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Full finite matching cost, including vanishing displacement variances

Each admissible cost uses actual changes z,w of the two standard innovations.
With incoming velocity difference d, the outgoing difference is a*d+z.
Matching the position requires r*d+(a*d+z)+√e*w=0. Only these linear
constraints are used. No covariance inverse or Fisher formula is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Bridge
open Filter Topology

/-- The entries of the list are (ratio, normalized variance). -/
def precision (a : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (r,e) :: xs => step a e r (precision a xs)

def feasible (a : ℝ) : List (ℝ × ℝ) → ℝ → Set ℝ
  | [], _ => {0}
  | (r,e) :: xs, d =>
    {c | ∃ z w b : ℝ, r*d + (a*d+z) + Real.sqrt e*w = 0 ∧
        b ∈ feasible a xs (a*d+z) ∧ c = z^2+w^2+b}

variable {a e r d x : ℝ}

theorem precision_nonneg {xs : List (ℝ × ℝ)} (h : ∀ p ∈ xs, 0 ≤ p.2) :
    0 ≤ precision a xs := by
  induction xs with
  | nil => exact le_rfl
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    have he : 0 ≤ e := h _ (List.mem_cons_self ..)
    have hx := ih (fun s hs => h _ (List.mem_cons_of_mem _ hs))
    dsimp only [precision, step]
    positivity

private theorem noise_square (he : 0 < e) {y w : ℝ} (hw : r*d+y+Real.sqrt e*w = 0) :
    (y+r*d)^2/e = w^2 := by
  rw [div_eq_iff he.ne', show y+r*d = -(Real.sqrt e*w) by linarith, neg_sq,
    mul_pow, Real.sq_sqrt he.le, mul_comm]

theorem constrained_step (he : 0 ≤ e) (hx : 0 ≤ x) (a r d : ℝ) :
    IsLeast {c : ℝ | ∃ z w : ℝ, r*d+(a*d+z)+Real.sqrt e*w = 0 ∧
      c = z^2+w^2+x*(a*d+z)^2} (step a e r x * d^2) := by
  rcases he.eq_or_lt with he|he
  · subst e
    rw [step_zero]
    constructor
    · exact ⟨-r*d-a*d, 0, by ring, by ring⟩
    · rintro _ ⟨z,w,hw,rfl⟩
      rw [Real.sqrt_zero, zero_mul] at hw
      rw [show z = -r*d-a*d by linarith]
      nlinarith only [sq_nonneg w]
  obtain ⟨⟨y,hy⟩,hm⟩ := step_minimum a r d he hx
  constructor
  · let w := -(r*d+y) / Real.sqrt e
    have hw : r*d+y+Real.sqrt e*w = 0 := by
      unfold w
      rw [mul_div_cancel₀ _ (by positivity : Real.sqrt e ≠ 0)]
      ring
    refine ⟨y-a*d,w,?_,?_⟩
    · rwa [add_sub_cancel]
    · rw [← hy, cost, noise_square he hw, add_sub_cancel]
  · rintro _ ⟨z,w,hw,rfl⟩
    have hl := hm (Set.mem_range_self (a*d+z))
    rwa [cost, noise_square he hw, add_sub_cancel_left] at hl

theorem matching_minimum (a d : ℝ) {xs : List (ℝ × ℝ)} (h : ∀ p ∈ xs, 0 ≤ p.2) :
    IsLeast (feasible a xs d) (precision a xs * d^2) := by
  induction xs generalizing d with
  | nil => simp [feasible, precision]
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    have he : 0 ≤ e := h _ (List.mem_cons_self ..)
    have hs : ∀ p ∈ xs, 0 ≤ p.2 := fun s hm => h _ (List.mem_cons_of_mem _ hm)
    have hm := constrained_step he (precision_nonneg (a := a) hs) a r d
    rw [feasible, precision]
    constructor
    · obtain ⟨z,w,hw,hc⟩ := hm.1
      exact ⟨z,w,_,hw,(ih _ hs).1,hc⟩
    · rintro _ ⟨z,w,b,hw,hb,rfl⟩
      exact (hm.2 ⟨z,w,hw,rfl⟩).trans (add_le_add_right ((ih _ hs).2 hb) _)

theorem constant_cost (a d : ℝ) (he : 0 ≤ e) (rs : List ℝ) :
    IsLeast (feasible a (rs.map (fun r => (r,e))) d) (info a e rs * d^2) := by
  have heq : precision a (rs.map (fun r => (r,e))) = info a e rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [precision, info, ih]
  rw [← heq]
  apply matching_minimum
  intro p hp
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact he

theorem symmetric_cost (d : ℝ) {t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {rs : List ℝ}
    (hr : ∀ r ∈ rs, 0 < r) :
    IsLeast (feasible a (rs.map (fun r => (r,t*Mirror.weight a r))) d)
      ((Mirror.pair a t rs).1 * d^2) := by
  have heq : precision a (rs.map (fun r => (r,t*Mirror.weight a r))) =
      (Mirror.pair a t rs).1 := by
    clear hr
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [precision, Mirror.pair, ih]
  rw [← heq]
  apply matching_minimum
  intro p hp
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hp
  exact (Mirror.epos ha ht (hr r hm)).le

assert_kernel_only constrained_step
assert_kernel_only matching_minimum
assert_kernel_only constant_cost
assert_kernel_only symmetric_cost
end TetraStereo.Engine.RingSaddle.Bridge
