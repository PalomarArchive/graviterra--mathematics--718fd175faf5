module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchTower

@[expose] public section

/-! # The gap between the two adaptive branch laws is uniform -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {r : Plan Site Z}

theorem Plan.Valid.ordered (h : r.Valid) {T : Mask} (e : Ordered r.mask T) :
    (∑ z, masked T (r.setting z) z) ≤ ∑ z, masked univ (r.setting z) z := by
  rcases e with t|t
  · apply le_trans _ (h.late (Subset.refl r.mask))
    rw [h.fixed t,h.fixed (Subset.refl r.mask)]
    have u := enlarge h.base (T := T) (E := univ) (fun _ _ _ _ => by simp) r.mask
    rwa [union_eq_left.mpr t] at u
  exact h.late t

omit [Fintype Z] in
theorem prior_probe (F : Site → Z → Bra) (z : Site → Z) :
    prior F z * probe (viewRay F z) univ = 15/4 * (law F false z - law F true z) := by
  rw [←born]
  simp only [prior,probe,D,mem_univ,ite_true,value,viewRay,point_mark,smul_mul_assoc,
    mul_smul_comm,half_smul,Fintype.prod_sum_type,Fin.prod_univ_three,s₀,s₁,s₂,s₃,s₄,s₅]
  ring

omit [Fintype Z] in
theorem masked_full (F : Site → Z → Bra) (z : Site → Z) :
    masked univ F z = 15/4*|law F false z - law F true z| := by
  have e := congrArg abs (prior_probe F z)
  rw [abs_mul,abs_mul,abs_of_nonneg (prior_ge _ _),
    abs_of_pos (by norm_num : (0:ℝ) < 15/4)] at e
  exact e

theorem Plan.Valid.mean_defect (h : r.Valid) :
    (∑ z, prior (r.setting z) z * defects r.mask (viewRay (r.setting z) z)) ≤
    (Fintype.card Mask:ℝ)*(15/4*∑ z, |law (r.setting z) false z - law (r.setting z) true z|) := by
  let g (T : Mask) (z : Site → Z) :=
    if Ordered r.mask T then masked T (r.setting z) z else 0
  have a (z) : prior (r.setting z) z * defects r.mask (viewRay (r.setting z) z) =
      ∑ T, g T z := by simp only [g,defects,mul_sum,mul_ite,mul_zero,masked]
  simp_rw [a]
  rw [sum_comm]
  have bound (T : Mask) :
      (∑ z, g T z) ≤ ∑ z, masked univ (r.setting z) z := by
    by_cases e : Ordered r.mask T
    · simpa only [g,e,ite_true] using h.ordered e
    simp only [g,e,ite_false,sum_const_zero]
    exact sum_nonneg fun _ _ => mul_nonneg (prior_ge _ _) (abs_nonneg _)
  apply (sum_le_sum fun T _ => bound T).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul,masked_full,←mul_sum]

assert_kernel_only Plan.Valid.mean_defect

end
end TetraStereo.Clar.Affinity.Batch
