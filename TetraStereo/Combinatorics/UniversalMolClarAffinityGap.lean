module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityPair

@[expose] public section

/-! # A uniform strict affinity gap on each resonant hexagon -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

/-- General frames have base 419/420. Vanishing Bloch third moments,
including all projective spin measurements, give the smaller base. -/
def base (balanced : Bool) : ℝ := if balanced then 1 - 8/2475 else 419/420

theorem base_pos (b : Bool) : 0 < base b := by cases b <;> norm_num [base]
theorem base_lt (b : Bool) : base b < 1 := by cases b <;> norm_num [base]

theorem overlap_ge (F : Site → Z → Bra) : 0 ≤ overlap F :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem gap (f : ∀ k, Frame (F k)) (b : Bool) (bal : b = true → ∀ i, Balanced (F i)) :
    overlap F ≤ base b := by
  have e := (moment_total f).trans
    (sum_le_sum (s := univ) fun i _ => row_loss f i b fun t => bal t i)
  simp only [sum_const,card_univ,site_card,nsmul_eq_mul] at e
  cases b <;> norm_num [base,factor] at e ⊢ <;> linarith

theorem general (f : ∀ k, Frame (F k)) : overlap F ≤ 419/420 :=
  gap f false (by simp)

theorem projective (f : ∀ k, Frame (F k)) (a : ∀ k, Balanced (F k)) :
    overlap F ≤ 1 - 8/2475 :=
  gap f true (fun _ => a)

assert_kernel_only gap
assert_kernel_only general
assert_kernel_only projective

end
end TetraStereo.Clar.Affinity
