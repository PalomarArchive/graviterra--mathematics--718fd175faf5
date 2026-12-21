module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenDeviation

@[expose] public section

/-! # A point mass at the mode equals a scaled absolute deviation -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def cut (j i : ℕ) : ℝ := if j < i then 1 else -1

def mode (t : ℝ) (n : ℕ) : ℕ := ⌊((n:ℝ)+1)*t⌋₊

theorem mode_floor (p : 0 < t) (n : ℕ) :
    (mode t n : ℝ) ≤ ((n:ℝ)+1)*t ∧ ((n:ℝ)+1)*t < (mode t n : ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem mode_ok (p : 0 < t) (q : t < 1) (n : ℕ) : mode t n ≤ n := by
  have a := mul_lt_mul_of_pos_left q (show (0:ℝ) < n+1 by positivity)
  have b : (mode t n : ℝ) < ↑(n+1) := by
    rw [Nat.cast_succ]
    linarith only [a,(mode_floor p n).1]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp b)

theorem at_cut (t : ℝ) (j n : ℕ) (u : j ≤ n) :
    avg t (n+1) (fun i => centered t (n+1) i * cut j i) =
      2*((n:ℝ)+1)*variance t * mass t n j := by
  rw [stein,avg,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le u))]
  · simp [cut]
    ring
  intro i _ h
  have e : (j < i+1) ↔ j < i := by omega
  simp [cut,e]

theorem cut_le (p : 0 < t) (q : t < 1) (u : j ≤ n) :
    2*((n:ℝ)+1)*variance t * mass t n j ≤ mad t (n+1) := by
  rw [←at_cut t j n u]
  apply avg_mono p.le q.le
  intro i
  unfold cut
  split
  · rw [mul_one]
    exact le_abs_self _
  rw [mul_neg_one]
  exact neg_le_abs _

theorem modal (p : 0 < t) (q : t < 1) (n : ℕ) :
    2*((n:ℝ)+1)*variance t * mass t n (mode t n) = mad t (n+1) := by
  rw [←at_cut t _ n (mode_ok p q n),mad]
  have e (i : ℕ) : centered t (n+1) i * cut (mode t n) i = |centered t (n+1) i| := by
    unfold centered cut
    rw [Nat.cast_succ]
    split
    next g =>
      have a : (mode t n : ℝ)+1 ≤ i := by exact_mod_cast g
      rw [mul_one,abs_of_nonneg (by linarith only [a,(mode_floor p n).2])]
    next g =>
      have a : (i:ℝ) ≤ mode t n := by exact_mod_cast le_of_not_gt g
      rw [mul_neg_one,abs_of_nonpos (by linarith only [a,(mode_floor p n).1])]
  simp only [e]

assert_kernel_only modal

end Bin

end
end TetraStereo.Clar.Hidden
