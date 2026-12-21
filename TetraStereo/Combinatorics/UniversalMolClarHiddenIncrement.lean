module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenMajority

@[expose] public section

/-! # The marginal value of a toss comes only from exact ties -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {t : ℝ} {k : ℕ} {x y : Result}

private theorem gain (lo : 0 ≤ t) (hi : t ≤ 1) (i j : ℕ) :
    value t 1 1 i (j+1) + value t 1 1 (i+1) j =
      value t 1 1 i j + if i = j then t * trial t i j else 0 := by
  have f : coin t false = (1-t)/2 := rfl
  have g : coin t true = (1+t)/2 := rfl
  simp only [value,one_mul]
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.ne,max_eq_right (trial_mono lo hi (by omega : i ≤ j+1)),
      max_eq_right (trial_mono lo hi (by omega : i+1 ≤ j)),
      max_eq_right (trial_mono lo hi h.le)]
    simp only [trial,pow_succ,f,g]
    ring
  · subst j
    rw [ite_eq_left rfl,max_eq_right (trial_mono lo hi (Nat.le_succ i)),
      max_eq_left (trial_mono lo hi (Nat.le_succ i)),max_self]
    simp only [trial,pow_succ,f,g]
    ring
  rw [ite_eq_right h.ne',max_eq_left (trial_mono lo hi (by omega : j+1 ≤ i)),
    max_eq_left (trial_mono lo hi (by omega : j ≤ i+1)),
    max_eq_left (trial_mono lo hi h.le)]
  simp only [trial,pow_succ,f,g]
  ring

theorem increment (lo : 0 ≤ t) (hi : t ≤ 1) (m : ℕ) :
    binomial t 1 1 (m+1) = binomial t 1 1 m +
      ∑ i ∈ range (m+1), (m.choose i : ℝ) * if i = m-i then t * trial t i (m-i) else 0 := by
  rw [binomial,binomial,Finset.sum_choose_succ_mul (value t 1 1),
    ←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i u => ?_
  have s : m+1-i = m-i+1 := by have := mem_range.mp u; omega
  rw [s,←mul_add,←mul_add,gain lo hi]

theorem even_majority (lo : 0 ≤ t) (hi : t ≤ 1) (k : ℕ) :
    majority t (2*(k+1)) = majority t (2*k+1) := by
  have h := increment lo hi (2*k+1)
  have z (i : ℕ) : i ≠ 2*k+1-i := by omega
  simp only [ite_eq_right (z _),mul_zero,sum_const_zero,add_zero,majority_eq lo hi] at h
  rw [Nat.mul_succ]
  linarith only [h]

theorem tie_gain (lo : 0 ≤ t) (hi : t ≤ 1) (k : ℕ) :
    majority t (2*(k+1)) = majority t (2*k) +
      t/2 * ((2*k).choose k : ℝ) * ((1-t^2)/4)^k := by
  rw [even_majority lo hi]
  have h := increment lo hi (2*k)
  rw [sum_eq_single k,majority_eq lo hi,majority_eq lo hi] at h
  · have e : 2*k-k = k := by omega
    rw [e,ite_eq_left rfl,trial,←mul_pow,show coin t true * coin t false = (1-t^2)/4
      by simp [coin];ring] at h
    linarith only [h]
  · intro i _ u
    rw [ite_eq_right (by omega : i ≠ 2*k-i),mul_zero]
  intro u
  exact False.elim (u (mem_range.mpr (by omega)))

assert_kernel_only even_majority
assert_kernel_only tie_gain

end
end TetraStereo.Clar.Hidden
