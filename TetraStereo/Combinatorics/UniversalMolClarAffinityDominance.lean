module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityLink
public import TetraStereo.Combinatorics.UniversalMolClarAffinityBinary

@[expose] public section

/-! # A pointwise comparison at every visible Pauli outcome -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

private theorem eq_norm {x y : ℂ} (a : (conj x * y).re = 0) :
    ‖x+y‖ = ‖x-y‖ := by
  have h : ‖x+y‖^2 = ‖x-y‖^2 := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply] at a ⊢
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem cancel {x y : ℂ} (a : (conj x * y).im = 0)
    (e : Complex.normSq x = Complex.normSq y) (z : x-y ≠ 0) : x+y = 0 := by
  have d : conj (x-y) * (x+y) = 0 := by
    apply Complex.ext <;> simp [Complex.normSq_apply] at a e ⊢ <;> linarith
  exact (mul_eq_zero.mp d).resolve_left (by simpa only [map_ne_zero_iff _ (starRingEnd ℂ).injective] using z)

theorem dom_scale : ‖scale false‖ = binaryBase true * ‖scale true‖ := by
  have u := binary_pos true
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg u.le (norm_nonneg _))).mp
  rw [mul_pow,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
    scale_norm,scale_norm,binaryBase,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num [den]

theorem dom_base : binaryBase true ^ 2 = (3:ℝ)/5 := by
  rw [binaryBase,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- Only the outcomes where the difference branch survives matter. -/
def Dominates (F : Site → Bool → Bra) : Prop :=
  ∀ z, block F true z ≠ 0 → ‖block F false z‖ ≤ binaryBase true * ‖block F true z‖

theorem dominates (p : Palette F C) (e : hits C false = hits C true)
    (k : ∀ z, (conj (term F false z) * term F true z).re = 0 ∨
      (conj (term F false z) * term F true z).im = 0) : Dominates F := by
  intro z n
  simp only [block,ite_true,Bool.false_eq_true,ite_false] at n ⊢
  rw [norm_mul,norm_mul,dom_scale,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (binary_pos true).le
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases u : term F false z = 0
  · simp [u]
  by_cases v : term F true z = 0
  · simp [v]
  rcases k z with a|a
  · exact (eq_norm a).le
  have d : Complex.normSq (term F false z) = Complex.normSq (term F true z) := by
    rw [level_nonzero p _ z u,level_nonzero p _ z v,level,level,e]
  rw [cancel a d (right_ne_zero_of_mul n),norm_zero]
  exact norm_nonneg _

theorem real_dominates (p : Palette F C) (r : RealRows F) (e : fixedColor C) : Dominates F := by
  refine dominates p (hits_fixed e _ _) fun z => Or.inr ?_
  have m : conj (conj (term F false z) * term F true z) =
      conj (term F false z) * term F true z := by rw [map_mul,real_term r true z,real_term r,real_term r]
  exact Complex.conj_eq_iff_im.mp m

assert_kernel_only dom_base
assert_kernel_only dominates
assert_kernel_only real_dominates

end
end TetraStereo.Clar.Affinity
