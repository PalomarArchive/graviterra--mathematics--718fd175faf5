module

public import TetraStereo.Engine.RingRotorSplitBridge

@[expose] public section

/-!
# Exchanging the two drift lengths in split Langevin dynamics

Both observations use the same displacement noise in position units. The
parameter t is its variance multiplier. The positive drift ratio is r and the
bath coefficient is a. All statements are deterministic and finite.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Mirror
open Bridge

def offset (a : ℝ) := (1 - a^2) / 2
def weight (a r : ℝ) := (1 + a^2) * (1 + r^2) / 2 + 2 * a * r
def gap (a t x y : ℝ) := 1 / t + offset a ^ 2 - (x + offset a) * (y + offset a)

def reverseStep (a e r y : ℝ) :=
  ((1 + r*a)^2 + (1 + e*a^2) * y) / (r^2 + e + e*y)

theorem swap {r : ℝ} (hr : 0 < r) (a e y : ℝ) :
    step a (e/r^2) (1/r) y = reverseStep a e r y := by
  unfold step reverseStep
  have h : 1 + e / r ^ 2 + e / r ^ 2 * y = (r^2 + e + e*y)/r^2 := by
    field_simp
  have h' : (1/r + a)^2 + ((1/r)^2 + e/r^2*a^2)*y =
      ((1+r*a)^2 + (1+e*a^2)*y)/r^2 := by
    field_simp
  rw [h, h', div_div_div_cancel_right₀ (by positivity : r^2 ≠ 0)]

theorem mirror_identity {a t r e x y : ℝ} (ht : 0 < t) (he : 0 < e)
    (hcal : e = t * weight a r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap a t (step a e r x) (reverseStep a e r y) =
    (r-a*e)^2 / ((1+e+e*x)*(r^2+e+e*y)) * gap a t x y := by
  have h₁ : 0 < 1+e+e*x := by positivity
  have h₂ : 0 < r^2+e+e*y := by positivity
  unfold gap offset step reverseStep
  field_simp
  rw [hcal]
  unfold weight
  ring

theorem contraction {a r x y e q : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (he : 0 < e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hqa : a^2 ≤ q) (hqe : 1 ≤ q*(1+e)) :
    (r-a*e)^2 / ((1+e+e*x)*(r^2+e+e*y)) ≤ q := by
  rw [div_le_iff₀ (by positivity : 0 < (1+e+e*x)*(r^2+e+e*y))]
  have hq : 0 ≤ q := (sq_nonneg a).trans hqa
  calc
    _ ≤ q * ((1+e)*(r^2+e)) := by
      nlinarith only [mul_le_mul_of_nonneg_right hqe (sq_nonneg r),
        mul_le_mul_of_nonneg_right hqa (sq_nonneg e),
        show 0 ≤ q*e by positivity, show 0 ≤ r*a*e by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      (by positivity) (by positivity)) hq

def pair (a t : ℝ) : List ℝ → ℝ × ℝ
  | [] => (0, 0)
  | r :: rs =>
    let p := pair a t rs
    let e := t * weight a r
    (step a e r p.1, reverseStep a e r p.2)

/-- Any common q at least a² and 1/(1+t/2) controls the product error. -/
theorem finite_product {a t q : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hqa : a^2 ≤ q) (hqt : 1 ≤ q*(1+t/2))
    (rs : List ℝ) (hr : ∀ r ∈ rs, 0 < r) :
    let p := pair a t rs
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ gap a t p.1 p.2 ∧
      gap a t p.1 p.2 ≤ q^rs.length * (1/t) := by
  have hq : 0 ≤ q := (sq_nonneg a).trans hqa
  induction rs with
  | nil =>
    simp only [pair, List.length_nil, pow_zero, one_mul, gap, zero_add, ← sq,
      add_sub_cancel_right]
    exact ⟨le_rfl, le_rfl, by positivity, le_rfl⟩
  | cons r rs ih =>
    obtain ⟨hx, hy, hg, hb⟩ := ih fun z hz => hr z (List.mem_cons_of_mem _ hz)
    have h : 0 < r := hr _ (List.mem_cons_self ..)
    have hw : 1/2 ≤ weight a r := by
      unfold weight
      nlinarith only [sq_nonneg a, sq_nonneg r, sq_nonneg (a*r),
        show 0 ≤ a*r by positivity]
    have he : 0 < t * weight a r := mul_pos ht (by linarith)
    have hqe : 1 ≤ q*(1+t*weight a r) := hqt.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_le_mul_of_nonneg_left hw ht.le]) hq)
    dsimp only [pair]
    refine ⟨?_, ?_, ?_⟩
    · unfold step
      positivity
    · unfold reverseStep
      positivity
    rw [mirror_identity ht he rfl hx hy]
    constructor
    · positivity
    · rw [List.length_cons, pow_succ' q rs.length]
      exact (mul_le_mul (contraction ha h he hx hy hqa hqe) hb hg hq).trans
        (le_of_eq (mul_assoc _ _ _).symm)

assert_kernel_only swap
assert_kernel_only mirror_identity
assert_kernel_only contraction
assert_kernel_only finite_product
end TetraStereo.Engine.RingSaddle.Mirror
