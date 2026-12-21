module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBlend

@[expose] public section

/-! # The Welch constraint in cyclic coordinates -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def outerMass (F : Site → Z → Bra) := rim (moment F)
def innerMass (F : Site → Z → Bra) := interior (moment F)
def skewMass (F : Site → Z → Bra) := rim (cube F)
def parallel (F : Site → Z → Bra) := side F p₀ p₂ p₄ * side F p₁ p₃ p₅

theorem side_ge (F : Site → Z → Bra) (p q r : Pair) : 0 ≤ side F p q r :=
  add_nonneg (add_nonneg (moment_ge F _ _) (moment_ge F _ _)) (moment_ge F _ _)

theorem outer_ge (F : Site → Z → Bra) : 0 ≤ outerMass F :=
  add_nonneg (side_ge F p₀ p₂ p₄) (side_ge F p₁ p₃ p₅)

theorem inner_ge (F : Site → Z → Bra) : 0 ≤ innerMass F := by
  unfold innerMass interior
  repeat' first | apply add_nonneg | exact moment_ge _ _ _

theorem parallel_bound (F : Site → Z → Bra) : parallel F ≤ (outerMass F)^2/4 := by
  change side F p₀ p₂ p₄ * side F p₁ p₃ p₅ ≤ (side F p₀ p₂ p₄ + side F p₁ p₃ p₅)^2/4
  linarith only [sq_nonneg (side F p₀ p₂ p₄ - side F p₁ p₃ p₅)]

theorem total_cyclic (F : Site → Z → Bra) :
    ∑ i, ∑ j, moment F i j =
      2*(outerMass F + innerMass F) + ∑ i, moment F i i := by
  simp only [outerMass,innerMass,rim,interior,Fintype.sum_sum_type,Fin.sum_univ_three]
  rw [moment_swap F s₁ s₀,moment_swap F s₃ s₂,moment_swap F s₅ s₄,
    moment_swap F s₂ s₁,moment_swap F s₄ s₃,moment_swap F s₀ s₅,
    moment_swap F s₂ s₀,moment_swap F s₃ s₁,moment_swap F s₄ s₂,
    moment_swap F s₅ s₃,moment_swap F s₀ s₄,moment_swap F s₁ s₅,
    moment_swap F s₃ s₀,moment_swap F s₄ s₁,moment_swap F s₅ s₂]
  simp only [s₀,s₁,s₂,s₃,s₄,s₅]
  ring

theorem welch_cyclic (f : ∀ i, Frame (F i)) : 3 ≤ outerMass F + innerMass F := by
  have h := moment_total f
  rw [total_cyclic] at h
  have g := sum_le_sum (s := univ) fun i _ => moment_le f i i
  rw [sum_const,card_univ,site_card] at g
  norm_num only [nsmul_eq_mul] at g
  linarith only [h,g]

assert_kernel_only welch_cyclic

end
end TetraStereo.Clar.Affinity.Cyclic
