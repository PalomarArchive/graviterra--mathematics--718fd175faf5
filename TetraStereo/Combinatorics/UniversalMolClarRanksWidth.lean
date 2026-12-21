module

public import TetraStereo.Combinatorics.UniversalMolClarRanksBlock

@[expose] public section

/-! # The width allowed by each rank budget

The complex rank gives the ordinary logarithmic cutoff. The real rank
gives the largest even integer at or below its logarithmic cutoff.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {k r s d : ℕ}

def ordinary (r : ℕ) := 1 + Nat.log 2 r
def roundEven (s : ℕ) := 2 * (ordinary s / 2)
def width (k r s : ℕ) := min k (min (ordinary r) (roundEven s))
def threshold (k r s : ℕ) := 2*k + width k r s
def realWidth (k r : ℕ) := min k (roundEven r)
def realOrder (k r : ℕ) := 2*k + realWidth k r

theorem width_real (k r : ℕ) : width k r r = realWidth k r := by
  unfold width realWidth roundEven
  omega

theorem threshold_real (k r : ℕ) : threshold k r r = realOrder k r := by
  rw [threshold,width_real,realOrder]

theorem round_even (s : ℕ) : Even (roundEven s) := ⟨ordinary s / 2,by rw [roundEven,two_mul]⟩

theorem rank_cut (r : ℕ) : r < 2^ordinary r := by
  rw [ordinary,add_comm]
  exact Nat.lt_pow_succ_log_self (by decide) r

theorem even_cut (s : ℕ) : s < 2^(roundEven s + 1) := by
  refine (rank_cut s).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  unfold roundEven
  omega

theorem lower_rank (hr : 1 ≤ r) (le : d ≤ width k r s) : 2^(d-1) ≤ r := by
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (Nat.pow_log_le_self 2 (by omega))
  unfold width ordinary at le
  omega

theorem odd_real_rank (hs : 1 ≤ s) (le : d ≤ width k r s) (odd : Odd d) : 2^d ≤ s := by
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨a,e⟩ := odd
  unfold width roundEven ordinary at le
  omega

theorem width_double (k : ℕ) (hr : 1 ≤ r) :
    width k r (2*r) = min k (ordinary r) := by
  have h : 2^(ordinary r) ≤ 2*r := by
    rw [ordinary,pow_add,pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have e : ordinary r < ordinary (2*r) := by
    by_contra! n
    exact (rank_cut (2*r)).not_ge ((Nat.pow_le_pow_right (by decide) n).trans h)
  unfold width roundEven
  omega

theorem threshold_double (k : ℕ) (hr : 1 ≤ r) : threshold k r (2*r) = order k r := by
  rw [threshold,width_double k hr,ordinary,order]

theorem width_cases (k r s : ℕ) :
    k ≤ width k r s ∨ r < 2^width k r s ∨
      Even (width k r s) ∧ s < 2^(width k r s + 1) := by
  by_cases a : k ≤ width k r s
  · exact .inl a
  right
  by_cases b : ordinary r ≤ width k r s
  · exact .inl ((rank_cut r).trans_le (Nat.pow_le_pow_right (by decide) b))
  have e : width k r s = roundEven s := by unfold width at *;omega
  rw [e]
  exact .inr ⟨round_even s,even_cut s⟩

theorem four : realOrder 4 1 = 8 ∧ (∀ i : Fin 6, realOrder 4 (2+i.val) = 10) ∧
    (∀ i : Fin 9, realOrder 4 (8+i.val) = 12) ∧ threshold 4 4 7 = 10 ∧
      threshold 4 4 8 = 11 := by decide +kernel

assert_kernel_only width_cases
assert_kernel_only lower_rank
assert_kernel_only odd_real_rank
assert_kernel_only threshold_real
assert_kernel_only threshold_double
assert_kernel_only four
end
end TetraStereo.Clar.Quantum.Ranks
