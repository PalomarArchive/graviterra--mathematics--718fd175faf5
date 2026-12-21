module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityYoung

@[expose] public section

/-! # Six-cycle geometry of the five-arm weighted test -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

/-- Projective versus general local outcomes. -/
def radius (b : Bool) : ℕ := if b then 15 else 17

def massAt (b : Bool) (i j : Site) : ℕ := if adjacent i j then radius b else 4

theorem massAt_pos (b : Bool) (i j : Site) : (0:ℝ) < massAt b i j := by
  unfold massAt radius
  split_ifs <;> norm_num

def speed (a : Bool) : ℕ := if a then 7 else 1

def fee (b : Bool) (i j k : Site) : ℕ :=
  if k = i ∨ k = j then 0 else speed (adjacent j k) * massAt b i k

def ceiling (b a : Bool) : ℕ := if a then 36 + radius b else 8 * radius b + 32

theorem fees (b : Bool) (i j : Site) (n : i ≠ j) :
    (∑ k, fee b i j k) ≤ ceiling b (adjacent i j) := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_three]
  revert b i j
  decide +kernel

def amount (b : Bool) (i j k : Site) : ℝ :=
  if k = i ∨ k = j then 0 else |tilt (adjacent j k)| * massAt b i k / massAt b i j

def allowance (b a : Bool) : ℝ :=
  ceiling b a / (15 * (if a then (radius b : ℝ) else 4))

theorem amount_le (b : Bool) (i j : Site) (n : i ≠ j) :
    (∑ k, amount b i j k) ≤ allowance b (adjacent i j) := by
  have eq (k) : amount b i j k = fee b i j k / (15 * (massAt b i j : ℝ)) := by
    unfold amount fee
    split
    · simp
    cases adjacent j k <;> norm_num [tilt,speed] <;> ring
  simp only [eq,←sum_div,←Nat.cast_sum]
  have t : (massAt b i j : ℝ) = (if adjacent i j then (radius b : ℝ) else 4) := by
    unfold massAt;split <;> simp
  unfold allowance
  rw [←t]
  exact div_le_div_of_nonneg_right (by exact_mod_cast fees b i j n)
    (mul_nonneg (by norm_num) (massAt_pos b i j).le)

def arm (a : Bool) : ℝ := if a then 8 else 5

def height (b : Bool) : ℝ := if b then 64 else 75

def cost (b : Bool) : ℝ := if b then 115 else 140

def ceilingMoment (b a : Bool) : ℝ :=
  arm a ^ 2 * (variance b a + allowance b a)

def overhead (b : Bool) : ℝ := 2 * 8^2 * remainder b true

theorem margin (b a : Bool) :
    2 * ceilingMoment b a - 12 * arm a * tilt a + 18 + 2 * overhead b +
      4 * height b ^ 2 / cost b ≤ 2 * height b * arm a * (rate a false - rate a true) := by
  cases b <;> cases a <;>
    norm_num [ceilingMoment,arm,variance,allowance,tilt,overhead,remainder,
      height,cost,rate,ceiling,radius]

assert_kernel_only fees
assert_kernel_only margin

end
end TetraStereo.Clar.Affinity
