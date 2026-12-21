module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityResponse

@[expose] public section

/-! # Combining the six paths and retaining the opposite-edge correction -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def opposite (F : Site → Z → Bra) :=
  moment F s₀ s₁ * moment F s₃ s₄ + moment F s₂ s₃ * moment F s₅ s₀ +
    moment F s₄ s₅ * moment F s₁ s₂

theorem opposite_ge (F : Site → Z → Bra) : 0 ≤ opposite F := by
  unfold opposite
  repeat' first | apply add_nonneg | exact mul_nonneg (moment_ge _ _ _) (moment_ge _ _ _)

theorem expense (F : Site → Z → Bra) (c d : ℝ) :
    (cycleCost F c d p₀ p₂ p₄ + cycleCost F c d p₁ p₃ p₅)/2 - (outerMass F)^2/4 =
      outerMass F + skewMass F/2 + (3/4+c)*innerMass F + (outerMass F)^2/12 +
        (d-2/3)*parallel F - d*opposite F := by
  simp only [cycleCost,outerMass,innerMass,skewMass,parallel,opposite,side,skew,
    stripCost,rim,interior]
  rw [moment_swap F s₄ s₁,moment_swap F s₃ s₀,moment_swap F s₅ s₂]
  ring

theorem budget (f : ∀ i, Frame (F i)) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (t : 8*c*d = 3) :
    variance F ≤ outerMass F + skewMass F/2 + (3/4+c)*innerMass F + (outerMass F)^2/12 +
        (d-2/3)*parallel F := by
  rw [variance_eq f]
  apply (sub_le_sub (blend_cost f hc hd t) (le_refl _)).trans
  rw [expense]
  exact sub_le_self _ (mul_nonneg hd (opposite_ge F))

theorem first_budget (f : ∀ i, Frame (F i)) :
    variance F ≤ outerMass F + skewMass F/2 + 21/16*innerMass F + (outerMass F)^2/12 := by
  linarith only [budget f (c := 9/16) (d := 2/3) (by norm_num) (by norm_num) (by norm_num)]

theorem second_budget (f : ∀ i, Frame (F i)) :
    variance F ≤ outerMass F + skewMass F/2 + 5/4*innerMass F + (outerMass F)^2/12 +
      parallel F/12 := by
  linarith only [budget f (c := 1/2) (d := 3/4) (by norm_num) (by norm_num) (by norm_num)]

assert_kernel_only first_budget
assert_kernel_only second_budget

end
end TetraStereo.Clar.Affinity.Cyclic
