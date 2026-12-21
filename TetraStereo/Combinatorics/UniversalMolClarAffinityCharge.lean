module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityCosts

@[expose] public section

/-! # The second moment is controlled by a sum of directed row costs -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

def spokes (i : Site) := univ.erase i

@[simp] theorem spoke (i j : Site) : j ∈ spokes i ↔ i ≠ j := by simp [spokes,ne_comm]

theorem symmetrical (i j : Site) : adjacent i j = adjacent j i := by
  revert i j
  decide +kernel

def chargeAt (F : Site → Z → Bra) (b : Bool) (i j k : Site) :=
  arm (adjacent i j)^2 *
    ((if k = j then variance b (adjacent i j) * moment F i j + remainder b (adjacent i j)
      else 0) + amount b i j k * moment F i j)

def edgeCost (F : Site → Z → Bra) (b : Bool) (i j : Site) :=
  ceilingMoment b (adjacent i j) * moment F i j +
    arm (adjacent i j)^2 * remainder b (adjacent i j)

theorem charge_bound (f : ∀ l, Frame (F l)) (ij : i ≠ j) (ik : i ≠ k) (b : Bool)
    (bal : b = true → Balanced (F i)) :
    arm (adjacent i j) * arm (adjacent i k) *
      paired F (fun z => radial F i j z * radial F i k z) ≤
    chargeAt F b i j k + chargeAt F b i k j := by
  by_cases h : j = k
  · subst k
    simp only [chargeAt,amount,eq_self,or_true,ite_true,zero_mul,add_zero]
    have e := mul_le_mul_of_nonneg_left (refined_diag f ij b bal) (sq_nonneg (arm (adjacent i j)))
    linarith only [e]
  have e := weight_cross f ij ik h (massAt_pos b i j) (massAt_pos b i k)
    (arm (adjacent i j)) (arm (adjacent i k))
  apply e.trans_eq
  simp only [chargeAt,amount,h,Ne.symm h,ij.symm,ik.symm,or_self,ite_false,zero_add,symmetrical k j]
  ring

theorem charge_sum (F : Site → Z → Bra) (b : Bool) (ij : i ≠ j) :
    (∑ k ∈ spokes i, chargeAt F b i j k) ≤ edgeCost F b i j := by
  have a : (∑ k ∈ spokes i, amount b i j k) = ∑ k, amount b i j k := by
    rw [spokes,sum_erase_eq_sub (mem_univ i)]
    simp [amount]
  simp only [chargeAt,←mul_sum,sum_add_distrib,sum_ite_eq',spoke,ite_eq_left ij,←sum_mul,a]
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (amount_le b i j ij) (moment_ge F i j)) (sq_nonneg (arm (adjacent i j)))
  unfold edgeCost ceilingMoment
  linarith only [m]

theorem extras (b : Bool) (i : Site) :
    (∑ j ∈ spokes i, arm (adjacent i j)^2 * remainder b (adjacent i j)) = overhead b := by
  have one (j) : arm (adjacent i j)^2 * remainder b (adjacent i j) =
      (↑(if adjacent i j then 1 else 0 : ℕ) : ℝ) * (8^2 * remainder b true) := by
    cases adjacent i j <;> cases b <;> norm_num [arm,remainder]
  rw [spokes,sum_erase_eq_sub (mem_univ i)]
  simp only [one,←sum_mul,←Nat.cast_sum,valence,no_loop]
  cases b <;> norm_num [overhead,remainder]

assert_kernel_only charge_bound
assert_kernel_only charge_sum

end
end TetraStereo.Clar.Affinity
