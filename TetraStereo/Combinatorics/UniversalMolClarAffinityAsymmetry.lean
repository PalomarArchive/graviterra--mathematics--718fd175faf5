module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityExpense

@[expose] public section

/-! # Third-moment correction for arbitrary local POVMs -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem skew_atom (f : ∀ i, Frame (F i)) (i j : Site) :
    cube F i j ≤ moment F i j - moment F i j ^ 2 := by
  let p : Pair := (i,j)
  let m := moment F i j
  have e (x : Twin Z) : chord F p x ^ 3 ≤
      (1-2*m) * (chord F p x ^ 2) + (2*m - m^2)*chord F p x + m^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (chord_le F p x)) (sq_nonneg (chord F p x+m))]
  have u := ex_mono (plain_ge F p) e
  rw [plain_cube,ex_add,ex_add,ex_left,ex_left,ex_const (plain_unit f p),
    plain_sq,plain_dot f] at u
  dsimp only [p,m] at u
  linarith only [u]

theorem six_squares (a b c d e g : ℝ) :
    (a+b+c+(d+e+g))^2/6 ≤ a^2+b^2+c^2+(d^2+e^2+g^2) := by
  let m := (a+b+c+(d+e+g))/6
  have h := add_nonneg (add_nonneg (add_nonneg (sq_nonneg (a-m)) (sq_nonneg (b-m)))
    (sq_nonneg (c-m))) (add_nonneg (add_nonneg (sq_nonneg (d-m)) (sq_nonneg (e-m)))
    (sq_nonneg (g-m)))
  unfold m at h
  linarith only [h]

theorem skew_cap (f : ∀ i, Frame (F i)) :
    skewMass F ≤ outerMass F - (outerMass F)^2/6 := by
  unfold skewMass outerMass rim
  linarith only [skew_atom f s₀ s₁,skew_atom f s₂ s₃,skew_atom f s₄ s₅,
    skew_atom f s₁ s₂,skew_atom f s₃ s₄,skew_atom f s₅ s₀,
    six_squares (moment F s₀ s₁) (moment F s₂ s₃) (moment F s₄ s₅)
      (moment F s₁ s₂) (moment F s₃ s₄) (moment F s₅ s₀)]

theorem skew_balanced (h : ∀ i, Balanced (F i)) : skewMass F = 0 := by
  simp only [skewMass,rim,cube_zero (h _),add_zero]

theorem arbitrary_variance (f : ∀ i, Frame (F i)) :
    variance F ≤ (outerMass F + innerMass F)^2/2 := by
  have h := welch_cyclic f
  linarith only [first_budget f,skew_cap f,inner_ge F,
    mul_le_mul_of_nonneg_left h (add_nonneg (outer_ge F) (inner_ge F))]

assert_kernel_only arbitrary_variance

end
end TetraStereo.Clar.Affinity.Cyclic
