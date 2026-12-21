module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenPolicy

@[expose] public section

/-! # Each optimal read is equivalent to two independent coin tosses -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {t : ℝ} {k : ℕ} {x y : Result}

def coin (t : ℝ) (b : Bool) := if b then (1+t)/2 else (1-t)/2

def coins (t : ℝ) (z : Bool × Bool) := coin t z.1 * coin t z.2

theorem coin_dist (lo : -1 ≤ t) (hi : t ≤ 1) : Distribution (coin t) := by
  constructor
  · intro z
    cases z <;> simp only [coin,Bool.false_eq_true,ite_false,ite_true] <;> linarith
  rw [Fintype.sum_bool]
  simp only [coin,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem coins_dist (lo : -1 ≤ t) (hi : t ≤ 1) : Distribution (coins t) := by
  have p := coin_dist lo hi
  refine ⟨fun z => mul_nonneg (p.1 z.1) (p.1 z.2),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [coins,←mul_sum,p.2,mul_one]

private theorem heads (t : ℝ) :
    coin t true * coin t true - coin (-t) true * coin (-t) true = t := by
  simp [coin]
  ring

private theorem tails (t : ℝ) :
    coin t false * coin t false - coin (-t) false * coin (-t) false = -t := by
  simp [coin]
  ring

private theorem middle (t : ℝ) :
    coin t true * coin t false = coin (-t) true * coin (-t) false := by
  simp [coin]
  ring

theorem coins_tv (h : 0 ≤ t) : variation (coins t) (coins (-t)) = t := by
  rw [variation,Fintype.sum_prod_type]
  have e : coin t false * coin t true = coin (-t) false * coin (-t) true := by
    rw [mul_comm,middle,mul_comm]
  simp only [Fintype.sum_bool,coins,heads,tails,middle t,e,sub_self,abs_zero,
    abs_neg,abs_of_nonneg h]
  ring

theorem coins_contrast (h : 0 ≤ t) : Contrast (intensity t) (coins t) (coins (-t)) := by
  rintro ⟨u,v⟩
  cases u <;> cases v
  · right
    rw [coins,coins,tails,abs_neg,abs_of_nonneg h]
    simp [coin,intensity]
    field_simp
    ring
  · left
    rw [coins,coins,mul_comm,middle,mul_comm]
  · exact .inl (middle t)
  right
  rw [coins,coins,heads,abs_of_nonneg h]
  simp [coin,intensity]
  field_simp
  ring

assert_kernel_only coins_tv
assert_kernel_only coins_contrast

end
end TetraStereo.Clar.Hidden
