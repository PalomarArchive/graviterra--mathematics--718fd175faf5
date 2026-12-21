module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenGarble

@[expose] public section

/-! # The two extremal binary branch experiments for arbitrary Pauli masks -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {r b : Bool} {n : ℕ}

/-- True for X/Z, false when the third Pauli axis is also allowed. -/
def paletteMode (r : Bool) : Mode := if r then .binary else .xyz

def peak (r : Bool) : ℝ := if r then 27/5 else 39/25

def ratioAt (r hi : Bool) : ℝ := if hi then peak r else 3/5

def high (r b : Bool) : ℝ := if b then (if r then 1/12 else 5/12)
    else (if r then 9/20 else 13/20)

def flipLaw (r b hi : Bool) : ℝ := if hi then high r b else 1-high r b

def trials (r b : Bool) {n : ℕ} (c : Fin n → Bool) := ∏ i, flipLaw r b (c i)

def branchMass (r : Bool) (n : ℕ) :=
  ∑ c : Fin n → Bool, min (trials r false c) (trials r true c)

theorem high_eq (r : Bool) : high r false = peak r * high r true := by
  cases r <;> norm_num [high,peak]

theorem low_eq (r : Bool) : 1 - high r false = 3/5 * (1 - high r true) := by
  cases r <;> norm_num [high]

theorem ratioAt_pos (r j : Bool) : 0 < ratioAt r j := by
  cases j <;> cases r <;> norm_num [ratioAt,peak]

theorem peak_gt (r : Bool) : 1 < peak r := by cases r <;> norm_num [peak]

theorem flip_ratio (r j : Bool) : flipLaw r false j = ratioAt r j * flipLaw r true j := by
  cases j
  · exact low_eq r
  exact high_eq r

theorem flip_pos (r b j : Bool) : 0 < flipLaw r b j := by
  cases j <;> cases r <;> cases b <;> norm_num [flipLaw,high]

theorem flip_dist (r b : Bool) : Distribution (flipLaw r b) :=
  ⟨fun j => (flip_pos r b j).le,by simp [flipLaw]⟩

theorem trial_pos (r b : Bool) (c : Fin n → Bool) : 0 < trials r b c :=
  prod_pos fun _ _ => flip_pos _ _ _

theorem trial_dist (r b : Bool) (n : ℕ) :
    Distribution (fun c : Fin n → Bool => trials r b c) := by
  refine ⟨fun c => (trial_pos r b c).le,?_⟩
  simpa only [(flip_dist r b).2,prod_const_one] using!
    (Fintype.prod_sum (fun _ : Fin n => flipLaw r b)).symm

theorem branchMass_pos (r : Bool) (n : ℕ) : 0 < branchMass r n :=
  sum_pos (fun c _ => lt_min (trial_pos r _ c) (trial_pos r _ c)) univ_nonempty

theorem branchMass_le (r : Bool) (n : ℕ) : branchMass r n ≤ 1 :=
  (sum_le_sum fun _ _ => min_le_left _ _).trans_eq (trial_dist r false n).2

assert_kernel_only branchMass_pos
assert_kernel_only branchMass_le

end
end TetraStereo.Clar.Hidden
