module

public import TetraStereo.HollowRestart
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-!
# Integral shears of the coordinate simplex

The cleared barycentric weights at (s,…,s) are 1 at the origin and
sH / Lᵢ at the coordinate intercepts. Modulo Lᵢ the latter weights are
zero except for weight i, which is congruent to −1.
-/

namespace Hollow.Shear
open Finset

def L (s i : ℕ) : ℕ := f s i + 1
def H (s n : ℕ) : ℕ := ∏ i ∈ range n, L s i
def weight (s n i : ℕ) : ℕ := s * (H s n / L s i)

variable {s n i j : ℕ}

private theorem H_succ (s n : ℕ) : H s (n+1) = H s n * L s n := by
  rw [H, H, prod_range_succ]

theorem prod_identity (s n : ℕ) : f s n = s * H s n := by
  induction n with
  | zero => simp [f, H]
  | succ n ih =>
    rw [H_succ, f, ← mul_assoc, ← ih]
    rfl

theorem product (hs : 0 < s) (n : ℕ) : H s n = f s n / s := by
  rw [prod_identity, Nat.mul_div_cancel_left _ hs]

theorem factor (s : ℕ) (hi : i < n) : L s i ∣ H s n :=
  dvd_prod_of_mem (L s) (mem_range.mpr hi)

private theorem coprime_lt (s : ℕ) (h : i < j) : Nat.Coprime (L s i) (L s j) := by
  obtain ⟨k, hk⟩ := dvd_mul_of_dvd_right (factor s h) s
  rw [show L s j = s * H s j + 1 by rw [L, prod_identity], hk,
    Nat.coprime_mul_left_add_right]
  simp

theorem pairwise (s : ℕ) (h : i ≠ j) : Nat.Coprime (L s i) (L s j) := by
  rcases lt_or_gt_of_ne h with lt | gt
  · exact coprime_lt s lt
  · exact (coprime_lt s gt).symm

theorem weight_eq (s : ℕ) (hi : i < n) : weight s n i = s * H s n / L s i := by
  rw [weight, Nat.mul_div_assoc _ (factor s hi)]

private theorem weight_succ (s : ℕ) (hi : i < n) :
    weight s (n+1) i = weight s n i * L s n := by
  rw [weight, weight, H_succ, mul_comm (H s n), Nat.mul_div_assoc _ (factor s hi)]
  ring

theorem sum_identity (s n : ℕ) : H s n = 1 + ∑ i ∈ range n, weight s n i := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have last : weight s (n+1) n = f s n := by
      rw [weight, H_succ, Nat.mul_div_cancel _ (show 0 < L s n from Nat.succ_pos _),
        prod_identity]
    have prior : ∑ i ∈ range n, weight s (n+1) i =
        (∑ i ∈ range n, weight s n i) * L s n := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => weight_succ s (mem_range.mp hi)
    rw [sum_range_succ, last, prior, H_succ, ih, L]
    ring

/-- Every weight except the distinguished one contains its intercept as a factor. -/
theorem other_weight (s : ℕ) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    L s i ∣ weight s n j := by
  apply dvd_mul_of_dvd_right
  have hprod : H s n / L s j = ∏ k ∈ (range n).erase j, L s k := by
    rw [H, ← prod_erase_mul _ _ (mem_range.mpr hj), Nat.mul_div_cancel _ (show 0 < L s j from Nat.succ_pos _)]
  rw [hprod]
  exact dvd_prod_of_mem _ (mem_erase.mpr ⟨hne, mem_range.mpr hi⟩)

/-- This is the congruence for the shear of the base. -/
theorem base_shear (s : ℕ) (hi : i < n) : L s i ∣ 1 + s * H s n / L s i := by
  rw [← weight_eq s hi]
  have hd := factor s hi
  rw [sum_identity, ← add_sum_erase _ _ (mem_range.mpr hi), ← add_assoc] at hd
  have rest : L s i ∣ ∑ j ∈ (range n).erase i, weight s n j := by
    refine dvd_sum fun j hj => ?_
    obtain ⟨ne, mem⟩ := mem_erase.mp hj
    exact other_weight s hi (mem_range.mp mem) (Ne.symm ne)
  exact (Nat.dvd_add_iff_left rest).mpr hd

private theorem weighted_mod (s : ℕ) (hi : i < n) (v : ℕ → ℤ) :
    (L s i : ℤ) ∣ v i + ∑ j ∈ range n, (weight s n j : ℤ) * v j := by
  rw [← add_sum_erase _ _ (mem_range.mpr hi), ← add_assoc]
  apply dvd_add
  · have h : L s i ∣ 1 + weight s n i := by rw [weight_eq s hi]; exact base_shear s hi
    have hz : (L s i : ℤ) ∣ 1 + (weight s n i : ℤ) := by exact_mod_cast h
    simpa only [add_mul, one_mul] using dvd_mul_of_dvd_left hz (v i)
  · refine dvd_sum fun j hj => dvd_mul_of_dvd_left ?_ (v j)
    obtain ⟨ne, mem⟩ := mem_erase.mp hj
    exact_mod_cast other_weight s hi (mem_range.mp mem) (Ne.symm ne)

/-- If the affine graph through the heights z₀, zᵢ takes a multiple of s
at (s,…,s), then its constant term is a multiple of s and each slope is
an integer. The hypothesis clears the denominators by H. -/
theorem vertical_shear (_hs : 0 < s) (z₀ : ℤ) (z : ℕ → ℤ)
    (h : (s : ℤ) * H s n ∣ (H s n : ℤ) * z₀ +
      ∑ j ∈ range n, (weight s n j : ℤ) * (z j - z₀)) :
    (s : ℤ) ∣ z₀ ∧ ∀ i, i < n → (L s i : ℤ) ∣ z i - z₀ := by
  constructor
  · have hz : (H s n : ℤ) = 1 + ∑ j ∈ range n, (weight s n j : ℤ) := by
      exact_mod_cast sum_identity s n
    have h0 := (dvd_mul_right (s : ℤ) (H s n : ℤ)).trans h
    rw [hz, add_mul, one_mul, sum_mul, add_assoc, ← sum_add_distrib] at h0
    apply (dvd_add_left _).mp h0
    refine dvd_sum fun j _ => ?_
    have hsj : (s : ℤ) ∣ (weight s n j : ℤ) := by
      rw [weight, Nat.cast_mul]
      exact dvd_mul_right _ _
    exact dvd_add (dvd_mul_of_dvd_left hsj _) (dvd_mul_of_dvd_left hsj _)
  · intro i hi
    have hd : (L s i : ℤ) ∣ (H s n : ℤ) := by exact_mod_cast factor s hi
    have hv := (dvd_mul_of_dvd_right hd (s : ℤ)).trans h
    have hsum := (dvd_add_right (dvd_mul_of_dvd_left hd z₀)).mp hv
    exact (dvd_add_left hsum).mp (weighted_mod s hi (fun j => z j - z₀))

end Hollow.Shear

assert_kernel_only Hollow.Shear.prod_identity
assert_kernel_only Hollow.Shear.product
assert_kernel_only Hollow.Shear.factor
assert_kernel_only Hollow.Shear.pairwise
assert_kernel_only Hollow.Shear.weight_eq
assert_kernel_only Hollow.Shear.sum_identity
assert_kernel_only Hollow.Shear.other_weight
assert_kernel_only Hollow.Shear.base_shear
assert_kernel_only Hollow.Shear.vertical_shear
