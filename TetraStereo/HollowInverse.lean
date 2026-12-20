module

public import TetraStereo.HollowShear

@[expose] public section

/-! The rank-one update giving the unimodular change of basis.
The identities concern the first n coordinates of integer vectors. -/
namespace Hollow.Shear
open Finset

def lin (s n : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  L s i * x i - (s : ℤ) * ∑ j ∈ range n, x j

def dot (s n : ℕ) (y : ℕ → ℤ) : ℤ := ∑ j ∈ range n, (weight s n j : ℤ) * y j

def back (s n : ℕ) (y : ℕ → ℤ) (i : ℕ) : ℤ := (y i + dot s n y) / L s i

variable {s n i : ℕ}

private theorem lp (s i : ℕ) : (0 : ℤ) < L s i := by
  exact_mod_cast (show 0 < L s i from Nat.succ_pos _)

private theorem mass (s n : ℕ) :
    (H s n : ℤ) = 1 + ∑ j ∈ range n, (weight s n j : ℤ) := by
  exact_mod_cast sum_identity s n

theorem component (s : ℕ) (hi : i < n) : (weight s n i : ℤ) * L s i = (s : ℤ) * H s n := by
  have h : weight s n i * L s i = s * H s n := by
    rw [weight, mul_assoc, Nat.div_mul_cancel (factor s hi)]
  exact_mod_cast h

theorem exact_division (s : ℕ) (hi : i < n) (v : ℕ → ℤ) :
    (L s i : ℤ) * back s n v i = v i + dot s n v := by
  unfold back dot
  apply Int.mul_ediv_cancel'
  rw [← add_sum_erase _ _ (mem_range.mpr hi), ← add_assoc]
  apply dvd_add
  · have h : L s i ∣ 1 + weight s n i := by rw [weight_eq s hi]; exact base_shear s hi
    have hz : (L s i : ℤ) ∣ 1 + (weight s n i : ℤ) := by exact_mod_cast h
    simpa only [add_mul, one_mul] using dvd_mul_of_dvd_left hz (v i)
  · refine dvd_sum fun j hj => dvd_mul_of_dvd_left ?_ (v j)
    obtain ⟨ne, mem⟩ := mem_erase.mp hj
    exact_mod_cast other_weight s hi (mem_range.mp mem) (Ne.symm ne)

private theorem diagonal (s n : ℕ) (x : ℕ → ℤ) :
    (∑ j ∈ range n, (weight s n j : ℤ) * (L s j * x j)) =
      (s : ℤ) * H s n * ∑ j ∈ range n, x j := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_assoc,component s (mem_range.mp hj)]

theorem back_lin (s : ℕ) (hi : i < n) (x : ℕ → ℤ) : back s n (lin s n x) i = x i := by
  apply mul_left_cancel₀ (lp s i).ne'
  rw [exact_division s hi]
  unfold dot lin
  simp only [mul_sub, sum_sub_distrib]
  rw [diagonal, ← sum_mul, mass s n]
  ring

theorem lin_back (s : ℕ) (hi : i < n) (v : ℕ → ℤ) : lin s n (back s n v) i = v i := by
  have h : (H s n : ℤ) * ((s : ℤ) * ∑ j ∈ range n, back s n v j) =
      (H s n : ℤ) * dot s n v := by
    rw [← mul_assoc, mul_comm (H s n : ℤ), ← diagonal]
    calc
      _ = ∑ j ∈ range n, (weight s n j : ℤ) * (v j + dot s n v) := by
        refine sum_congr rfl fun j hj => ?_
        rw [exact_division s (mem_range.mp hj)]
      _ = _ := by
        simp only [mul_add, sum_add_distrib]
        rw [← sum_mul, mass s n, add_mul, one_mul]
        rfl
  have hp : (H s n : ℤ) ≠ 0 := by
    have h' := sum_identity s n
    omega
  unfold lin
  rw [exact_division s hi,mul_left_cancel₀ hp h]
  ring

theorem apex (s : ℕ) (hi : i < n) :
    lin s n (fun j => weight s n j) i = s := by
  unfold lin
  rw [mul_comm (L s i : ℤ), component s hi, mass s n]
  ring

end Hollow.Shear

assert_kernel_only Hollow.Shear.component
assert_kernel_only Hollow.Shear.exact_division
assert_kernel_only Hollow.Shear.back_lin
assert_kernel_only Hollow.Shear.lin_back
assert_kernel_only Hollow.Shear.apex
#print axioms Hollow.Shear.lin_back
