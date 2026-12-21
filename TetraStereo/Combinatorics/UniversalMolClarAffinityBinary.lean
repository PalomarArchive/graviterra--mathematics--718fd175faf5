module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityRatio

@[expose] public section

/-! # The stronger affinity bounds for binary Pauli masks -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

def binaryBase (fixed : Bool) : ℝ := (if fixed then 12 else 14) / Real.sqrt 240

theorem binary_pos (b : Bool) : 0 < binaryBase b := by
  cases b <;> simp [binaryBase]

theorem binary_lt (b : Bool) : binaryBase b < 1 := by
  have u : 14 < Real.sqrt 240 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 240),Real.sqrt_nonneg 240]
  unfold binaryBase
  rw [div_lt_iff₀ (by positivity),one_mul]
  split <;> linarith

theorem binary (p : Palette F C) (r : RealRows F) (h : ∀ i, C i ≠ 2)
    (b : Bool) (fixed : b = true → fixedColor C) : overlap F ≤ binaryBase b := by
  have e := sum_le_sum (s := univ) fun z _ => binary_one p r h b fixed z
  rw [sum_add_distrib,←mul_sum,←mul_sum,←Complex.re_sum,
    total_cross p.frame (by decide : false ≠ true),sum_add_distrib,
    term_total p.frame,term_total p.frame] at e
  rw [binaryBase,le_div_iff₀ (by positivity),mul_comm,overlap]
  cases b <;> norm_num [multiplier] at e ⊢ <;> linarith

assert_kernel_only binary

end
end TetraStereo.Clar.Affinity
