module

public import TetraStereo.HollowIntegralFeedback
public import TetraStereo.HollowRestart
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# The long tail of the diameter descent

The recursion here uses the actual Sylvester thresholds. There is no
real-root rounding or limit of an infinite sum. Each step in ranks seven
and higher halves the remaining budget for covering-radius loss.
-/

namespace Hollow.Integral

def scale (n : ℕ) : ℕ := 1500*2^n

theorem scale_next (n : ℕ) : scale (n+1) = 2 * scale n := by
  unfold scale
  rw [pow_succ]
  ring

theorem power_next {i t : ℕ} (hi : 3 ≤ i) (ht : 4 ≤ t) :
    (2*t)^(i+1) ≤ (t^i)^2 := by
  have h : 2^(i+1) ≤ t^(i-1) := calc
    2^(i+1) ≤ 2^(2*(i-1)) := pow_le_pow_right₀ (by decide) (by omega)
    _ = 4^(i-1) := by rw [pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_left ht _
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  rw [← pow_add, ← pow_mul, show i-1+(i+1) = i*2 by omega]

theorem factorial_step {i : ℕ} (hi : 3 ≤ i) :
    (i+1).factorial ≤ i.factorial^2 := by
  have p : i+1 ≤ i.factorial := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [Nat.factorial_succ]
      exact (show i+1+1 ≤ (i+1)*(i+1) by nlinarith).trans (Nat.mul_le_mul_left _ ih)
  rw [Nat.factorial_succ, pow_two]
  exact Nat.mul_le_mul_right _ p

theorem tail_size (n : ℕ) :
    (n+7).factorial * scale n ^ (n+7) ≤ f 1 (n+6) ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have ht : 4 ≤ scale n := by
      unfold scale
      have p : 0 < (2:ℕ)^n := by positivity
      omega
    rw [show n+1+7=n+7+1 by omega,show n+1+6=n+6+1 by omega,scale_next]
    refine (Nat.mul_le_mul (factorial_step (by omega)) (power_next (by omega) ht)).trans ?_
    rw [← mul_pow, f]
    exact Nat.pow_le_pow_left (ih.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega))) _

/-- V is ordinary volume, J the maximum lattice chord, μ the covering radius.
Only dimensions at least five occur in these fields. -/
structure Tail (d : ℕ) (V J μ : ℕ → ℝ) : Prop where
  hollow : 1 ≤ μ d
  large : ∀ i, 5 ≤ i → i ≤ d → (f 1 (i-1) : ℝ)^2 ≤ (i.factorial : ℝ)*V i
  pos : ∀ i, 5 ≤ i → i ≤ d → 0 < J i
  diameter : ∀ i, 5 ≤ i → i ≤ d → V i ≤ J i ^ i
  drop : ∀ i, 5 ≤ i → i ≤ d → μ i ≤ μ (i-1) + 1/J i
  length : ∀ i, 5 ≤ i → i ≤ d → J (i-1) ≤ 2*J i
  volume : ∀ i, 5 ≤ i → i ≤ d → V i ≤ J i * V (i-1)
  torus : J 5 ≤ 12 → 11 ≤ μ 5*12 → 11*V 5 ≤ 12^5

namespace Tail

variable {d : ℕ} {V J μ : ℕ → ℝ} (h : Tail d V J μ)
include h

theorem tail_chord (n : ℕ) (le : n+7 ≤ d) : (scale n : ℝ) ≤ J (n+7) := by
  have q : ((n+7).factorial : ℝ) * (scale n : ℝ)^(n+7) ≤ (f 1 (n+6) : ℝ)^2 := by
    exact_mod_cast tail_size n
  have v := h.large (n+7) (by omega) le
  rw [show n+7-1=n+6 by omega] at v
  have p : (0:ℝ) < (n+7).factorial := by exact_mod_cast Nat.factorial_pos _
  have z := ((mul_le_mul_iff_right₀ p).mp (q.trans v)).trans
    (h.diameter (n+7) (by omega) le)
  by_contra! e
  exact z.not_gt (pow_lt_pow_left₀ e (h.pos _ (by omega) le).le (by omega))

theorem tail_loss (n : ℕ) (le : n+6 ≤ d) : 1-μ (n+6) < 2/(scale n : ℝ) := by
  have p : 0 < scale n := by unfold scale; positivity
  have pr : (0:ℝ) < scale n := by exact_mod_cast p
  rcases eq_or_lt_of_le le with e | l
  · rw [e]
    exact lt_of_le_of_lt (sub_nonpos.mpr h.hollow) (by positivity)
  have b := tail_loss (n+1) (by omega)
  rw [show n+1+6=n+7 by omega,scale_next,Nat.cast_mul,Nat.cast_ofNat,
    show 2/(2*(scale n : ℝ)) = 1/(scale n : ℝ) by field_simp] at b
  have a := h.drop (n+7) (by omega) (by omega)
  rw [show n+7-1=n+6 by omega] at a
  have c := one_div_le_one_div_of_le pr (h.tail_chord n (by omega))
  rw [show 2/(scale n : ℝ) = 2*(1/(scale n : ℝ)) by ring]
  linarith only [a,b,c]
termination_by d-(n+6)
decreasing_by omega

theorem size_five (le : 5 ≤ d) : 27000 < V 5 := by
  have v := h.large 5 le_rfl le
  norm_num [f,Nat.factorial] at v
  linarith only [v]

theorem size_six (le : 6 ≤ d) : 14000000000 < V 6 := by
  have v := h.large 6 (by decide) le
  norm_num [f,Nat.factorial] at v
  linarith only [v]

theorem mu_five (le : 5 ≤ d) : 977/1000 < μ 5 := by
  rcases eq_or_lt_of_le le with e | l
  · rw [e]; linarith only [h.hollow]
  have v := (h.size_six l).trans_le (h.diameter 6 (by decide) l)
  have j : 48 < J 6 := by
    by_contra! e
    linarith only [v,pow_le_pow_left₀ (h.pos 6 (by decide) l).le e 6]
  have a := h.tail_loss 0 l
  norm_num [scale] at a
  have b : μ 6 ≤ μ 5 + 1/J 6 := h.drop 6 (by decide) l
  linarith only [a,b,one_div_lt_one_div_of_lt (by norm_num) j]

theorem j_five (le : 5 ≤ d) : 12 < J 5 := by
  by_contra! e
  have b := h.torus e (by linarith only [h.mu_five le])
  linarith only [b,h.size_five le]

end Tail

end Hollow.Integral

assert_kernel_only Hollow.Integral.power_next
assert_kernel_only Hollow.Integral.factorial_step
assert_kernel_only Hollow.Integral.tail_size
assert_kernel_only Hollow.Integral.Tail.tail_chord
assert_kernel_only Hollow.Integral.Tail.tail_loss
assert_kernel_only Hollow.Integral.Tail.mu_five
assert_kernel_only Hollow.Integral.Tail.j_five
#print axioms Hollow.Integral.Tail.j_five
