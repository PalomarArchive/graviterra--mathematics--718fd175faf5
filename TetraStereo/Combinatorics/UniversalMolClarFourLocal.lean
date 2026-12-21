module

public import TetraStereo.Combinatorics.UniversalMolClarFourCert

@[expose] public section

/-! # A complex ratio and its conjugate separate an ordered pair -/
namespace TetraStereo.Clar.Four
open Finset
open scoped ComplexConjugate
noncomputable section

def feature (x : ℂ) (k : Fin 4) : ℂ :=
  (if first k then x else 1) * (if second k then conj x else 1)

theorem feature_ne {x : ℂ} (nx : x ≠ 0) (k : Fin 4) : feature x k ≠ 0 := by
  unfold feature
  split_ifs <;> simp [nx]

theorem feature_div (x y : ℂ) (k : Fin 4) :
    feature (x/y) k = feature x k / feature y k := by
  unfold feature
  split_ifs <;> simp [div_mul_div_comm]

def Separates (x : Fin 4 → ℂ) :=
  ∀ c : Fin 4 → ℂ, (∀ i, ∑ j, feature (x i) j * c j = 0) → c = 0

def points (p q a u : Bool) (i : Fin 4) :=
  embed (num p q i) / embed (den p q a u i)

theorem clear (p q a u : Bool) (i j : Fin 4) : embed (localBox p q a u i j) =
    (embed (den p q a u i) * conj (embed (den p q a u i))) * feature (points p q a u i) j := by
  have n : embed (den p q a u i) ≠ 0 := by
    rw [den,mul]
    exact mul_ne_zero (nz (links _ _ _ _)) (nz (links _ _ _ _))
  have t : conj (embed (den p q a u i)) ≠ 0 := by simp [n]
  simp only [localBox,mul,adj,feature,points,map_div₀]
  split_ifs <;> field_simp

theorem solve (p q a u : Bool) : Separates (points p q a u) := by
  intro c h
  apply invert _ (certified p q a u)
  intro i
  simp only [clear,mul_assoc,←mul_sum,h,mul_zero]

assert_kernel_only solve
end
end TetraStereo.Clar.Four
