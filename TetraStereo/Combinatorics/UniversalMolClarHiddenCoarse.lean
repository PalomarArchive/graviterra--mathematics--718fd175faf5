module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenPOVM

@[expose] public section

/-! # Coarsening and unrestricted finite local effects -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I Z : Type*} [Fintype I] [Fintype Z] {M : Sites I → Z → Quantum.Obs Bool}

theorem coarse_dist {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {R : A → ℝ} {P : C → ℝ} (e : (A × B) ≃ C) (g : ∀ x, R x = ∑ y, P (e (x,y)))
    (h : Distribution P) : Distribution R := by
  constructor
  · intro x; rw [g]; exact sum_nonneg fun _ _ => h.1 _
  simpa only [g,Fintype.sum_prod_type] using (Equiv.sum_comp e P).trans h.2

theorem coarse_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {R S : A → ℝ} {P Q : C → ℝ} (e : (A × B) ≃ C)
    (g : ∀ x, R x = ∑ y, P (e (x,y))) (h : ∀ x, S x = ∑ y, Q (e (x,y))) :
    variation R S ≤ variation P Q := by
  unfold variation
  conv_rhs => rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  rw [g,h,←sum_sub_distrib,←sum_div]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by norm_num)

theorem record_dist (h : ∀ i, POVM (M i)) {v : Bits I → ℂ}
    (t : Quantum.energy (Quantum.vector v) = 1) : Distribution (record M v) := by
  obtain ⟨F,f,e⟩ := refined h
  exact coarse_dist finer (e v) (table_dist f t)

theorem Layout.povm {J : Type*} [Fintype J] {n : ℕ} (l : Layout I J n)
    (h : ∀ i, POVM (M i)) :
    variation (record M (l.cat false)) (record M (l.cat true)) ≤ (419/420:ℝ)^n := by
  obtain ⟨F,f,e⟩ := refined h
  exact (coarse_le finer (e _) (e _)).trans (l.frames f)

assert_kernel_only record_dist
assert_kernel_only Layout.povm

end
end TetraStereo.Clar.Hidden
