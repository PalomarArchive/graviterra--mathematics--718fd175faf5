module

public import Mathlib.Data.Nat.Choose.Central
public import TetraStereo.Combinatorics.UniversalMolClarHiddenIncrement

@[expose] public section

/-! # An exact central binomial formula and two telescoping sums -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {t : ℝ} {k : ℕ} {x y : Result}

def central (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k

theorem central_pos (k : ℕ) : 0 < central k :=
  div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos k)) (by positivity)

theorem central_zero : central 0 = 1 := by simp [central]

theorem central_step (k : ℕ) :
    (2*((k:ℝ)+1)) * central (k+1) = (2*k+1) * central k := by
  have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.succ_mul_centralBinom_succ k)
  push_cast at e
  rw [central,central,pow_succ]
  field_simp
  linarith only [e]

theorem central_mass (k : ℕ) : ∑ i ∈ range k, central i = 2*k * central k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,central_step]
    ring

theorem central_moment (k : ℕ) :
    ∑ i ∈ range k, central i * i = (2*k * central k) * ((k:ℝ)-1)/3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,central_step]
    ring

def series (d : ℝ) (k : ℕ) := ∑ i ∈ range k, central i * (1-d)^i

theorem series_eq (lo : 0 ≤ t) (hi : t ≤ 1) (k : ℕ) :
    majority t (2*k) = (1 + t * series (t^2) k) / 2 := by
  induction k with
  | zero => norm_num [majority,trial,winner,series]
  | succ k ih =>
    rw [tie_gain lo hi,ih,series,series,sum_range_succ,central,
      Nat.centralBinom_eq_two_mul_choose,div_pow]
    ring

assert_kernel_only series_eq

end
end TetraStereo.Clar.Hidden
