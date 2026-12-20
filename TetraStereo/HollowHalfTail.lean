module

public import TetraStereo.HollowIntegralTail

@[expose] public section

/-! Sylvester growth for width two, with an explicit loss in covering
radius. The first test uses fourteen copies of the four-dimensional
image in the torus. -/
namespace Hollow.Half
open Hollow.Integral

def weight (i : ℕ) : ℕ := i.factorial * 2^(i+1)

def step (n : ℕ) : ℕ := 3000*2^n

theorem step_next (n : ℕ) : step (n+1) = 2 * step n := by
  unfold step
  rw [pow_succ]
  ring

theorem weight_step {i : ℕ} (hi : 3 ≤ i) : weight (i+1) ≤ (weight i)^2 := by
  unfold weight
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul (factorial_step hi) (pow_le_pow_right₀ (by decide) (by omega))

theorem growth (n : ℕ) :
    weight (n+6) * step n ^ (n+6) ≤ f 2 (n+5) ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have ht : 4 ≤ step n := by
      unfold step
      have p : 0 < (2:ℕ)^n := by positivity
      omega
    rw [show n+1+6=n+6+1 by omega,show n+1+5=n+5+1 by omega,step_next]
    refine (Nat.mul_le_mul (weight_step (by omega)) (power_next (by omega) ht)).trans ?_
    rw [← mul_pow, f]
    exact Nat.pow_le_pow_left (ih.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega))) _

structure Tail (d : ℕ) (V J μ : ℕ → ℝ) : Prop where
  hollow : 1 ≤ μ d
  large : ∀ i, 4 ≤ i → i ≤ d → (f 2 (i-1) : ℝ)^2 ≤ (weight i:ℝ)*V i
  pos : ∀ i, 4 ≤ i → i ≤ d → 0 < J i
  diameter : ∀ i, 4 ≤ i → i ≤ d → V i ≤ J i ^ i
  drop : ∀ i, 4 ≤ i → i ≤ d → μ i ≤ μ (i-1) + 1/J i
  length : 5 ≤ d → J 4 ≤ 2*J 5
  volume : ∀ i, 4 ≤ i → i ≤ d → V i ≤ J i * V (i-1)
  torus : J 4 ≤ 15 → 14 ≤ μ 4*15 → 14*V 4 ≤ 15^4

namespace Tail

variable {d : ℕ} {V J μ : ℕ → ℝ} (h : Tail d V J μ)
include h

theorem chord (n : ℕ) (le : n+6 ≤ d) : (step n : ℝ) ≤ J (n+6) := by
  have q : (weight (n+6) : ℝ) * (step n : ℝ)^(n+6) ≤ (f 2 (n+5) : ℝ)^2 := by
    exact_mod_cast growth n
  have v := h.large (n+6) (by omega) le
  rw [show n+6-1=n+5 by omega] at v
  have p : (0:ℝ) < weight (n+6) := by unfold weight; positivity
  have z := ((mul_le_mul_iff_right₀ p).mp (q.trans v)).trans
    (h.diameter (n+6) (by omega) le)
  by_contra! e
  exact z.not_gt (pow_lt_pow_left₀ e (h.pos _ (by omega) le).le (by omega))

theorem loss (n : ℕ) (le : n+5 ≤ d) : 1-μ (n+5) < 2/(step n : ℝ) := by
  have p : 0 < step n := by unfold step; positivity
  have pr : (0:ℝ) < step n := by exact_mod_cast p
  rcases eq_or_lt_of_le le with e | l
  · rw [e]
    exact lt_of_le_of_lt (sub_nonpos.mpr h.hollow) (by positivity)
  have b := loss (n+1) (by omega)
  rw [show n+1+5=n+6 by omega,step_next,Nat.cast_mul,Nat.cast_ofNat,
    show 2/(2*(step n : ℝ)) = 1/(step n : ℝ) by field_simp] at b
  have a := h.drop (n+6) (by omega) (by omega)
  rw [show n+6-1=n+5 by omega] at a
  have c := one_div_le_one_div_of_le pr (h.chord n (by omega))
  rw [show 2/(step n : ℝ) = 2*(1/(step n : ℝ)) by ring]
  linarith only [a,b,c]
termination_by d-(n+5)
decreasing_by omega

theorem size_four (le : 4 ≤ d) : 4200 < V 4 := by
  have v := h.large 4 le_rfl le
  norm_num [f,Nat.factorial,weight] at v
  linarith only [v]

theorem size_five (le : 5 ≤ d) : 1380000000 < V 5 := by
  have v := h.large 5 (by decide) le
  norm_num [f,Nat.factorial,weight] at v
  linarith only [v]

theorem mu_four {y : ℝ} (le : 4 ≤ d) (yp : 0 < y)
    (lo : 5 ≤ d → y ≤ J 5) : 1 - 2/3000 - 1/y ≤ μ 4 := by
  rcases eq_or_lt_of_le le with eq|lt
  · rw [eq]
    linarith only [h.hollow,one_div_pos.mpr yp]
  have q := h.loss 0 lt
  norm_num [step] at q
  have b : μ 5 ≤ μ 4 + 1/J 5 := h.drop 5 (by decide) lt
  linarith only [q,b,one_div_le_one_div_of_le yp (lo lt)]

theorem start (le : 4 ≤ d) : 9/10 ≤ μ 3 := by
  have q := h.mu_four le (show (0:ℝ) < 65 by norm_num) (by
    intro lt
    by_contra! z
    have v := h.diameter 5 (by decide) lt
    linarith only [h.size_five lt,v,pow_le_pow_left₀ (h.pos 5 (by decide) lt).le z.le 5])
  have l : 15 < J 4 := by
    by_contra! z
    have b := h.torus z (by linarith only [q])
    linarith only [b,h.size_four le]
  have m : μ 4 ≤ μ 3 + 1/J 4 := h.drop 4 le_rfl le
  linarith only [q,m,one_div_lt_one_div_of_lt (by norm_num) l]

theorem improve {a u y : ℝ} (le : 4 ≤ d) (vp : V 3 < u) (up : 0 < u)
    (yp : 0 < y) (cap : 2*u*y^2 ≤ 1380000000)
    (gap : a ≤ 1-2/3000-1/y-u/4200) : a ≤ μ 3 := by
  have q := h.mu_four le yp (by
    intro lt
    by_contra! z
    have b : V 5 ≤ J 5 * V 4 := h.volume 5 (by decide) lt
    have c : V 4 ≤ J 4 * V 3 := h.volume 4 le_rfl le
    have p := h.pos 5 (by decide) lt
    have g := c.trans ((mul_le_mul_of_nonneg_left vp.le (h.pos _ le_rfl le).le).trans
      (mul_le_mul_of_nonneg_right (h.length lt) up.le))
    have e := b.trans (mul_le_mul_of_nonneg_left g p.le)
    linarith only [h.size_five lt,e,cap,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p.le z.le 2) up.le])
  have l : 1/J 4 ≤ u/4200 := by
    rw [div_le_div_iff₀ (h.pos 4 le_rfl le) (by norm_num : (0:ℝ)<4200)]
    have c : V 4 ≤ J 4 * V 3 := h.volume 4 le_rfl le
    linarith only [h.size_four le,c,mul_le_mul_of_nonneg_left vp.le (h.pos 4 le_rfl le).le]
  have m : μ 4 ≤ μ 3 + 1/J 4 := h.drop 4 le_rfl le
  linarith only [q,m,l,gap]

end Tail
end Hollow.Half

assert_kernel_only Hollow.Half.growth
assert_kernel_only Hollow.Half.step_next
assert_kernel_only Hollow.Half.weight_step
assert_kernel_only Hollow.Half.Tail.chord
assert_kernel_only Hollow.Half.Tail.loss
assert_kernel_only Hollow.Half.Tail.size_four
assert_kernel_only Hollow.Half.Tail.size_five
assert_kernel_only Hollow.Half.Tail.mu_four
assert_kernel_only Hollow.Half.Tail.start
assert_kernel_only Hollow.Half.Tail.improve
#print axioms Hollow.Half.Tail.improve
