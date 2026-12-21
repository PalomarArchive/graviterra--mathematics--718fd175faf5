module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityAlternation

@[expose] public section

/-! # A common statistic using all fifteen pair channels -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def rim (g : Site → Site → ℝ) :=
  g s₀ s₁ + g s₂ s₃ + g s₄ s₅ + (g s₁ s₂ + g s₃ s₄ + g s₅ s₀)

def interior (g : Site → Site → ℝ) :=
  g s₀ s₂ + g s₁ s₃ + g s₂ s₄ + g s₃ s₅ + g s₄ s₀ + g s₅ s₁ +
    g s₀ s₃ + g s₁ s₄ + g s₂ s₅

def score (F : Site → Z → Bra) (z : Site → Z) :=
  let g i j := radial F i j z
  rim g + 1/2 * interior g

omit [Fintype Z] in
theorem even_score (F : Site → Z → Bra) (z : Site → Z) :
    score F z = paths F p₀ p₂ p₄ (view p₀ z) (view p₂ z) (view p₄ z) := by
  simp only [score,rim,interior,radial,paths,view,joinedScore,chord,strip]
  rw [dot_swap F s₄ s₁]
  ring

omit [Fintype Z] in
theorem odd_score (F : Site → Z → Bra) (z : Site → Z) :
    score F z = paths F p₁ p₃ p₅ (view p₁ z) (view p₃ z) (view p₅ z) := by
  simp only [score,rim,interior,radial,paths,view,joinedScore,chord,strip]
  rw [dot_swap F s₃ s₀,dot_swap F s₅ s₂]
  ring

def evenPairs : (Site → Z) ≃ (Twin Z × Twin Z × Twin Z) where
  toFun z := (view p₀ z,view p₂ z,view p₄ z)
  invFun x := Sum.elim ![x.1.1,x.2.1.1,x.2.2.1] ![x.1.2,x.2.1.2,x.2.2.2]
  left_inv z := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl
  right_inv _ := rfl

def oddPairs : (Site → Z) ≃ (Twin Z × Twin Z × Twin Z) where
  toFun z := (view p₁ z,view p₃ z,view p₅ z)
  invFun x := Sum.elim ![x.2.2.2,x.1.2,x.2.1.2] ![x.1.1,x.2.1.1,x.2.2.1]
  left_inv z := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl
  right_inv _ := rfl

assert_kernel_only even_score
assert_kernel_only odd_score

end
end TetraStereo.Clar.Affinity.Cyclic
