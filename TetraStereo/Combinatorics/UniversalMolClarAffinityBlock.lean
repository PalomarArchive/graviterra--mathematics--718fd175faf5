module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityIdentity

@[expose] public section

/-! # Normalized orthogonal real hexagon superpositions -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def den (b : Bool) : ℝ := if b then 12 else 20
def scale (b : Bool) : ℂ := ((Real.sqrt (den b))⁻¹ : ℝ)
def coefficient (b s : Bool) := if b && s then -scale b else scale b

@[simp] theorem scale_real (b : Bool) : conj (scale b) = scale b := by simp [scale]
@[simp] theorem coefficient_real (b s : Bool) : conj (coefficient b s) = coefficient b s := by
  unfold coefficient
  split_ifs <;> simp
theorem scale_sq (b : Bool) : scale b * scale b = ((den b)⁻¹ : ℝ) := by
  have d : 0 ≤ den b := by cases b <;> norm_num [den]
  unfold scale
  rw [←Complex.ofReal_mul,←sq,inv_pow,Real.sq_sqrt d]

/-- False selects the sum, true the difference. -/
def block (F : Site → Z → Bra) (b : Bool) (z : Site → Z) :=
  scale b * (if b then term F false z - term F true z else term F false z + term F true z)

omit [Fintype Z] in
theorem expansion (F : Site → Z → Bra) (b : Bool) (z : Site → Z) :
    block F b z = ∑ s, coefficient b s * term F s z := by
  cases b <;> simp [block,coefficient] <;> ring

theorem block_orthogonal (f : ∀ k, Frame (F k)) :
    ∑ z, conj (block F false z) * block F true z = 0 := by
  let P := term F false
  let Q := term F true
  have e (z) : conj (block F false z) * block F true z =
      scale false * scale true * ((conj (P z) * P z - conj (P z) * Q z) +
        (conj (Q z) * P z - conj (Q z) * Q z)) := by
    simp [block,P,Q]
    ring
  simp only [e,←mul_sum,sum_add_distrib,sum_sub_distrib,P,Q,total_self f,
    total_cross f (by decide : false ≠ true),total_cross f (by decide : true ≠ false)]
  ring

omit [Fintype Z] in
theorem plus_square (z : Site → Z) :
    conj (block F false z) * block F false z =
      (20:ℂ)⁻¹ * ((conj (term F false z) * term F false z + conj (term F true z) * term F true z)
        + (conj (term F false z) * term F true z + conj (term F true z) * term F false z)) := by
  have e : scale false * scale false = (20:ℂ)⁻¹ := by rw [scale_sq];norm_num [den]
  rw [←e]
  simp [block]
  ring

omit [Fintype Z] in
theorem minus_square (z : Site → Z) :
    conj (block F true z) * block F true z =
      (12:ℂ)⁻¹ * ((conj (term F false z) * term F false z + conj (term F true z) * term F true z)
        - (conj (term F false z) * term F true z + conj (term F true z) * term F false z)) := by
  have e : scale true * scale true = (12:ℂ)⁻¹ := by rw [scale_sq];norm_num [den]
  rw [←e]
  simp [block]
  ring

theorem block_unit (f : ∀ k, Frame (F k)) (b : Bool) :
    ∑ z, conj (block F b z) * block F b z = 1 := by
  cases b <;> simp only [plus_square,minus_square,←mul_sum,sum_add_distrib,sum_sub_distrib,
    total_self f,total_cross f (by decide : false ≠ true),
    total_cross f (by decide : true ≠ false)] <;> norm_num

assert_kernel_only block_orthogonal
assert_kernel_only block_unit

end
end TetraStereo.Clar.Affinity
