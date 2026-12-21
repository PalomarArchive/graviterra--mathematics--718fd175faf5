module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBinomial

@[expose] public section

/-! # Equal priors give a majority tail with ties counted by halves -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {t : ℝ} {k : ℕ} {x y : Result}

/-- Weight for i heads and j tails, with a fair coin in a tie. -/
def winner (i j : ℕ) : ℝ := if j < i then 1 else if i = j then 1/2 else 0

/-- The exact binomial majority probability. The chance of heads is (1+t)/2. -/
def majority (t : ℝ) (m : ℕ) :=
  ∑ i ∈ range (m+1), (m.choose i : ℝ) * (winner i (m-i) * trial t i (m-i))

theorem trial_mono (lo : 0 ≤ t) (hi : t ≤ 1) {i j : ℕ} (e : i ≤ j) :
    trial t i j ≤ trial t j i := by
  have u := coin_dist (t := t) (by linarith) hi
  have c : coin t false ≤ coin t true := by simp [coin]; linarith
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  simp only [trial,pow_add]
  have g := pow_le_pow_left₀ (u.1 false) c d
  have k := mul_nonneg (pow_nonneg (u.1 true) i) (pow_nonneg (u.1 false) i)
  linarith only [mul_le_mul_of_nonneg_left g k]

theorem winner_value (lo : 0 ≤ t) (hi : t ≤ 1) (i j : ℕ) :
    value t 1 1 i j = winner i j * trial t i j + winner j i * trial t j i := by
  simp only [value,one_mul,winner]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,h.asymm,max_eq_right (trial_mono lo hi h.le)]
  · simp [h]
    ring
  simp [h,h.ne,h.asymm,max_eq_left (trial_mono lo hi h.le)]

theorem majority_eq (lo : 0 ≤ t) (hi : t ≤ 1) (m : ℕ) :
    binomial t 1 1 m = 2 * majority t m := by
  have e : (∑ i ∈ range (m+1), (m.choose i : ℝ) * (winner (m-i) i * trial t (m-i) i))
      = majority t m := by
    rw [majority,←sum_range_reflect]
    apply sum_congr rfl
    intro i h
    have u := Nat.le_of_lt_succ (mem_range.mp h)
    rw [Nat.add_sub_cancel,Nat.sub_sub_self u,Nat.choose_symm u]
  simp only [binomial,winner_value lo hi,mul_add,sum_add_distrib,e]
  rw [two_mul]
  rfl

assert_kernel_only majority_eq

end
end TetraStereo.Clar.Hidden
