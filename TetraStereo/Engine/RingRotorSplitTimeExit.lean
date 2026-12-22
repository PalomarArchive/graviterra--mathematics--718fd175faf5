module

public import TetraStereo.Engine.RingRotorSplitBridge
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# The finite precision barrier is a two-sided exit event

A clock is a chronological list of logarithmic drift ratios. An upper hit at
the k-th partial sum needs another observation, so k must be strictly less
than the record length. A tie at the lower boundary does not kill the walk.
-/
set_option autoImplicit false
noncomputable section
open Real
namespace TetraStereo.Engine.RingSaddle.SplitTime

open Bridge

def partialSum (xs : List ℝ) (k : ℕ) := (xs.take k).sum

def upperHit (L h : ℝ) (xs : List ℝ) : Prop :=
  ∃ k < xs.length, h ≤ partialSum xs k ∧ ∀ j ≤ k, h - L ≤ partialSum xs j

@[simp] theorem partialSum_zero (xs : List ℝ) : partialSum xs 0 = 0 := by
  simp [partialSum]

@[simp] theorem partialSum_cons (x : ℝ) (xs : List ℝ) (k : ℕ) :
    partialSum (x :: xs) (k+1) = x + partialSum xs k := by
  simp [partialSum]

theorem hit_cons (L h x : ℝ) (xs : List ℝ) :
    upperHit L h (x :: xs) ↔ h ≤ L ∧ (h ≤ 0 ∨ upperHit L (h-x) xs) := by
  constructor
  · rintro ⟨k, hk, ht, hd⟩
    have h₀ := hd 0 (Nat.zero_le _)
    rw [partialSum_zero] at h₀
    refine ⟨by linarith, ?_⟩
    cases k with
    | zero => exact Or.inl (by simpa using ht)
    | succ k =>
      rw [partialSum_cons] at ht
      refine Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, by linarith, ?_⟩
      intro j hj
      have := hd (j+1) (Nat.succ_le_succ hj)
      rw [partialSum_cons] at this
      linarith
  · rintro ⟨hl, hn | ⟨k, hk, ht, hd⟩⟩
    · refine ⟨0, by simp, by simpa using hn, ?_⟩
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj, partialSum_zero]
      linarith
    · refine ⟨k+1, Nat.succ_lt_succ hk, by rw [partialSum_cons]; linarith, ?_⟩
      intro j hj
      cases j with
      | zero => rw [partialSum_zero]; linarith
      | succ j =>
        rw [partialSum_cons]
        linarith only [hd j (Nat.le_of_succ_le_succ hj)]

private theorem scaled_le (L h x w : ℝ) :
    exp (2*h) ≤ (exp x)^2 * min w (1 / exp (-(2*L))) ↔
      h-x ≤ L ∧ exp (2*(h-x)) ≤ w := by
  have he : exp (2*h) = (exp x)^2 * exp (2*(h-x)) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [he, mul_le_mul_iff_right₀ (by positivity : 0 < (exp x)^2), one_div, exp_neg,
    inv_inv, le_min_iff, exp_le_exp, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), and_comm]

/-- The guard h ≤ L on the right remembers the lower boundary at S₀ = 0. -/
theorem barrier_exit (L h : ℝ) (xs : List ℝ) :
    upperHit L h xs ↔
      h ≤ L ∧ exp (2*h) ≤ barrier (exp (-(2*L))) (xs.map exp) := by
  induction xs generalizing h with
  | nil => simp [upperHit, barrier, not_le.mpr (exp_pos _)]
  | cons x xs ih =>
    rw [hit_cons, ih, List.map_cons, barrier, le_max_iff, scaled_le,
      exp_le_one_iff, show 2*h ≤ 0 ↔ h ≤ 0 by constructor <;> intro h₀ <;> linarith]

/-- The log-barrier comparison for threshold xL, including x = 1. -/
theorem log_exit {L x : ℝ} (hl : 0 < L) (hx : x ≤ 1) (xs : List ℝ) (hn : xs ≠ []) :
    x*L ≤ log (barrier (exp (-(2*L))) (xs.map exp)) / 2 ↔
    ∃ k < xs.length, x*L ≤ partialSum xs k ∧
      ∀ j ≤ k, (x-1)*L ≤ partialSum xs j := by
  have hp : 0 < barrier (exp (-(2*L))) (xs.map exp) := by
    cases xs with
    | nil => contradiction
    | cons x xs => rw [List.map_cons, barrier]; exact lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hxl : x*L ≤ L := by nlinarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm (x*L), ← exp_le_exp, exp_log hp,
    sub_mul, one_mul]
  exact ((barrier_exit L (x*L) xs).trans (and_iff_right hxl)).symm

private theorem exp_split (h x : ℝ) :
    (exp x)^2 * exp (2*(h-x)) = exp (2*h) := by
  rw [sq, ← exp_add, ← exp_add]
  congr 1
  ring

/-- A downward exit bounds the information of every finite continuation.
Only the prefix through the exit is charged. -/
theorem lower_exit_cost {L h a C : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ C)
    (xs : List ℝ) (k : ℕ) (hk : k < xs.length)
    (hstep : ∀ z ∈ xs.take (k+1), (exp z + a)^2 ≤ C)
    (hbefore : ∀ j ≤ k, partialSum xs j ≤ h)
    (hhit : partialSum xs (k+1) ≤ h-L) :
    info a (exp (-(2*L))) (xs.map exp) ≤
      (((k : ℝ)+1)*C + 1) * exp (2*h) := by
  induction k generalizing xs h with
  | _ =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      rw [List.map_cons, info]
      have hb := hbefore 0 (Nat.zero_le _)
      rw [partialSum_zero] at hb
      have h₀ : 1 ≤ exp (2*h) := one_le_exp_iff.mpr (by linarith)
      have h₁ : (exp x + a)^2 ≤ C := hstep _ (by simp)
      have hg : (exp x + a)^2 ≤ C * exp (2*h) :=
        h₁.trans (le_mul_of_one_le_right (by linarith) h₀)
      have hy := (step_minimum a (exp x) 1 (exp_pos (-(2*L)))
        (info_nonneg a (exp_pos (-(2*L))).le (xs.map exp))).2
      simp only [one_pow, mul_one] at hy
      first
      | have hz := hy (Set.mem_range_self 0)
        simp only [cost, mul_one, zero_sub, neg_sq, zero_add, zero_pow (by decide : 2 ≠ 0),
          mul_zero, add_zero] at hz
        have ha' : a^2 ≤ C * exp (2*h) := by
          nlinarith only [hg, mul_nonneg ha (exp_pos x).le, sq_nonneg (exp x)]
        simp only [partialSum_cons, partialSum_zero, add_zero] at hhit
        have he : (exp x)^2 / exp (-(2*L)) ≤ exp (2*h) := by
          rw [sq, ← exp_add, ← exp_sub, exp_le_exp]
          linarith
        push_cast
        nlinarith only [hz, ha', he]
      | rename_i k ih
        have ht := ih (h := h-x) xs (Nat.lt_of_succ_lt_succ hk)
          (fun z hz => hstep z (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem x hz))
          (fun j hj => by
            have := hbefore (j+1) (Nat.succ_le_succ hj)
            rw [partialSum_cons] at this
            linarith)
          (by rw [partialSum_cons] at hhit; linarith)
        have hz := hy (Set.mem_range_self (-(exp x)))
        simp only [cost, mul_one, neg_add_cancel, zero_pow (by decide : 2 ≠ 0), zero_div,
          add_zero, neg_sq] at hz
        have htt := mul_le_mul_of_nonneg_left ht (sq_nonneg (exp x))
        rw [mul_left_comm ((exp x)^2) (((k : ℝ)+1)*C + 1), exp_split] at htt
        push_cast
        nlinarith only [hz, hg, htt]

theorem info_append_mono (a : ℝ) {e : ℝ} (he : 0 < e) (xs ys : List ℝ) :
    info a e xs ≤ info a e (xs ++ ys) := by
  induction xs with
  | nil => simpa only [info, List.nil_append] using info_nonneg a he.le ys
  | cons x xs ih =>
    rw [List.cons_append, info, info]
    have h₁ := step_minimum a x 1 he (info_nonneg a he.le xs)
    have h₂ := step_minimum a x 1 he (info_nonneg a he.le (xs ++ ys))
    obtain ⟨z, hz⟩ := h₂.1
    have hl := h₁.2 (Set.mem_range_self z)
    simp only [one_pow, mul_one, cost] at hz hl
    nlinarith only [hl, hz, mul_le_mul_of_nonneg_right ih (sq_nonneg z)]

/-- A successful upper exit needs one more observation to pay for the incoming
gap. The lower bound survives every finite continuation, independent of its
length and of its ratios. -/
theorem upper_exit_cost {L h a C : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ C)
    (xs : List ℝ) (k : ℕ) (hk : k < xs.length)
    (hstep : ∀ z ∈ xs.take (k+1), (exp z + a)^2 ≤ C ∧
      1 + exp (-(2*L)) ≤ C * (exp z + a)^2)
    (hhit : h ≤ partialSum xs k) (hbefore : ∀ j ≤ k, h-L ≤ partialSum xs j) :
    exp (2*h) ≤ ((k : ℝ)+1)*C * info a (exp (-(2*L))) (xs.map exp) := by
  have hl : (xs.take (k+1)).length = k+1 := by
    rw [List.length_take, min_eq_left hk]
  have hhit' : upperHit L h (xs.take (k+1)) := by
    refine ⟨k, by rw [hl]; exact Nat.lt_succ_self _, ?_, ?_⟩
    · simpa only [partialSum, List.take_take, min_eq_left (Nat.le_succ k)] using hhit
    · intro j hj
      simpa only [partialSum, List.take_take, min_eq_left (hj.trans (Nat.le_succ k))]
        using hbefore j hj
  have hh := ((barrier_exit L h _).mp hhit').2
  have hs := (sandwich ha (exp_pos (-(2*L))) hc ((xs.take (k+1)).map exp) (by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    exact ⟨(exp_pos z).le, hstep z hz⟩)).2
  rw [List.length_map, hl, Nat.cast_add, Nat.cast_one] at hs
  have hmono := info_append_mono a (exp_pos (-(2*L)))
    ((xs.take (k+1)).map exp) ((xs.drop (k+1)).map exp)
  rw [← List.map_append, List.take_append_drop] at hmono
  have hpos : 0 ≤ C := by linarith
  exact hh.trans (hs.trans (mul_le_mul_of_nonneg_left hmono (by positivity)))

/-- At the first range crossing the maximum estimates half the log information
for every longer record. The previous range is at most L, and a final jump
bounded by K allows overshoot by at most K. The bound on the first jump
covers the case where time zero attains the minimum. -/
theorem first_range_bounds {L K M m a C : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ C)
    (xs : List ℝ) (n : ℕ) (hn : n+1 < xs.length)
    (hstep : ∀ z ∈ xs.take (n+2), (exp z + a)^2 ≤ C ∧
      1 + exp (-(2*L)) ≤ C * (exp z + a)^2)
    (hfirst : partialSum xs 1 ≤ K)
    (hlast : |partialSum xs (n+1) - partialSum xs n| ≤ K)
    (hprev : ∀ i ≤ n, ∀ j ≤ n, partialSum xs i - partialSum xs j ≤ L)
    (hcross : L ≤ M - m)
    (hext : ∀ j ≤ n+1, partialSum xs j ∈ Set.Icc m M)
    (hM : ∃ k ≤ n+1, partialSum xs k = M)
    (hm : ∃ j ≤ n+1, partialSum xs j = m) :
    let J := info a (exp (-(2*L))) (xs.map exp)
    exp (2*(M-K)) ≤ ((n : ℝ)+2)*C*J ∧
      J ≤ (((n : ℝ)+1)*C+1)*exp (2*(M+K)) := by
  obtain ⟨k, hk, hmax⟩ := hM
  obtain ⟨j, hj, hmin⟩ := hm
  have hK := (abs_nonneg _).trans hlast
  have hL := hprev 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  obtain ⟨hl, hu⟩ := abs_le.mp hlast
  have hover : M - m ≤ L + K := by
    rw [← hmax, ← hmin]
    rcases Nat.eq_or_lt_of_le hk with rfl' | hk'
    · rw [rfl']
      rcases Nat.eq_or_lt_of_le hj with rfl'' | hj'
      · rw [rfl'']; linarith
      · linarith only [hu, hprev n le_rfl j (Nat.le_of_lt_succ hj')]
    · rcases Nat.eq_or_lt_of_le hj with rfl'' | hj'
      · rw [rfl'']; linarith only [hl, hprev k (Nat.le_of_lt_succ hk') n le_rfl]
      · linarith only [hK, hprev k (Nat.le_of_lt_succ hk') j (Nat.le_of_lt_succ hj')]
  have hC : 0 ≤ C := by linarith
  have hJ := info_nonneg a (exp_pos (-(2*L))).le (xs.map exp)
  have hd : ∃ i ≤ n, partialSum xs (i+1) ≤ M+K-L := by
    cases j with
    | zero =>
      rw [partialSum_zero] at hmin
      exact ⟨0, Nat.zero_le _, by linarith⟩
    | succ j => exact ⟨j, Nat.le_of_succ_le_succ hj, by linarith⟩
  obtain ⟨i, hi, hbot⟩ := hd
  constructor
  · have hupp := upper_exit_cost ha hc xs k (hk.trans_lt hn)
      (fun z hz => hstep _ (List.take_subset_take_left xs (Nat.succ_le_succ hk) hz))
      (h := M-K) (by linarith) (fun p hp => by linarith only [hover, (hext p (hp.trans hk)).1])
    have hkr : (k : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hk
    exact hupp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hC) hJ)
  · have hlow := lower_exit_cost ha hc xs i (by omega)
      (fun z hz => (hstep _ (List.take_subset_take_left xs (by omega : i+1 ≤ n+2) hz)).1)
      (h := M+K) (fun p hp => by linarith only [hK, (hext p (by omega)).2]) hbot
    have hir : (i : ℝ) ≤ n := by exact_mod_cast hi
    exact hlow.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hir hC]) (exp_pos _).le)

assert_kernel_only barrier_exit
assert_kernel_only log_exit
assert_kernel_only upper_exit_cost
assert_kernel_only lower_exit_cost
assert_kernel_only first_range_bounds

end TetraStereo.Engine.RingSaddle.SplitTime
