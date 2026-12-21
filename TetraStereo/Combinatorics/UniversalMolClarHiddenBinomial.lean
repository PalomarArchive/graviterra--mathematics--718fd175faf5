module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenDecision
public import TetraStereo.Combinatorics.UniversalMolClarHiddenCoins

@[expose] public section

/-! # Exact binomial decision formula for paired flips -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

def trial (t : ℝ) (i j : ℕ) := (coin t true)^i * (coin t false)^j

def value (t a b : ℝ) (i j : ℕ) := max (a * trial t i j) (b * trial t j i)

def binomial (t a b : ℝ) (m : ℕ) :=
  ∑ i ∈ range (m+1), (m.choose i : ℝ) * value t a b i (m-i)

theorem true_coin (t : ℝ) : coin (-t) true = coin t false := by simp [coin,sub_eq_add_neg]
theorem false_coin (t : ℝ) : coin (-t) false = coin t true := by simp [coin]

theorem paired_reward (t : ℝ) (k : ℕ) (a b : ℝ) :
    reward (coins t) (coins (-t)) k a b = reward (coin t) (coin (-t)) (2*k) a b := by
  induction k generalizing a b with
  | zero => simp [reward]
  | succ k ih =>
    rw [Nat.mul_succ,reward,Fintype.sum_prod_type,reward]
    simp only [reward,ih,coins,mul_assoc]

theorem binomial_reward (t : ℝ) (m : ℕ) (a b : ℝ) :
    reward (coin t) (coin (-t)) m a b = binomial t a b m := by
  induction m generalizing a b with
  | zero => simp [reward,binomial,value,trial]
  | succ m ih =>
    rw [reward,Fintype.sum_bool,ih,ih,binomial,binomial,binomial,
      Finset.sum_choose_succ_mul (value t a b),add_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have s : m+1-i = m-i+1 := by have := mem_range.mp hi; omega
      rw [s,false_coin]
      simp only [value,trial,pow_succ]
      congr 2 <;> ring
    refine sum_congr rfl fun i _ => ?_
    rw [true_coin]
    simp only [value,trial,pow_succ]
    congr 2 <;> ring

theorem exact_reward (t : ℝ) (k : ℕ) (a b : ℝ) :
    reward (coins t) (coins (-t)) k a b = binomial t a b (2*k) :=
  (paired_reward t k a b).trans (binomial_reward t _ _ _)

assert_kernel_only binomial_reward
assert_kernel_only exact_reward

end
end TetraStereo.Clar.Hidden
