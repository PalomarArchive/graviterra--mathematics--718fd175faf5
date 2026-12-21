module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBalance

@[expose] public section

/-! # A universal overlap gap from all fifteen correlations -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem blend_contrast (f : ∀ i, Frame (F i)) :
    (outerMass F + innerMass F)^2 ≤ 120 * (1-overlap F) * variance F := by
  let a (z) := Real.sqrt (law F false z)
  let b (z) := Real.sqrt (law F true z)
  let x (z) := a z - b z
  let y (z) := (a z + b z)*tailored F z
  have u (z) : x z * y z = law F false z * tailored F z - law F true z * tailored F z := by
    rw [show x z * y z = (a z ^ 2 - b z ^ 2)*tailored F z from by unfold x y;ring]
    rw [show a z ^ 2 = law F false z from Real.sq_sqrt (Complex.normSq_nonneg _),
      show b z ^ 2 = law F true z from Real.sq_sqrt (Complex.normSq_nonneg _),sub_mul]
  have s : (∑ z, x z * y z) = 4/15*(outerMass F + innerMass F) := by
    simp only [u,sum_sub_distrib]
    exact signal f
  have l (z) : x z ^ 2 = 2*loss (law F false z) (law F true z) := by
    rw [show x z ^ 2 = a z ^ 2 - 2*a z*b z + b z ^ 2 from sub_sq _ _]
    rw [show a z ^ 2 = law F false z from Real.sq_sqrt (Complex.normSq_nonneg _),
      show b z ^ 2 = law F true z from Real.sq_sqrt (Complex.normSq_nonneg _)]
    unfold loss a b
    ring
  have d : (∑ z, y z ^ 2) ≤ 64/15*variance F := by
    rw [variance,ex,mul_sum]
    exact sum_le_sum fun z _ =>
      blend_step (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (tailored F z)
  have h := (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_mul_of_nonneg_left d (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [s,l,←mul_sum,all_loss f] at h
  linarith only [h]

/-- True for a balanced frame at each site, in particular all local bases. -/
def limit (b : Bool) : ℝ := if b then 49/50 else 59/60

theorem limit_pos (b) : 0 < limit b := by cases b <;> norm_num [limit]
theorem limit_lt (b) : limit b < 1 := by cases b <;> norm_num [limit]

theorem gap (f : ∀ i, Frame (F i)) (b : Bool)
    (g : b = true → ∀ i, Balanced (F i)) : overlap F ≤ limit b := by
  have u : 0 ≤ 1 - overlap F := by
    rw [←all_loss f]
    exact sum_nonneg fun _ _ => loss_ge (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have t := mul_nonneg (by norm_num : (0:ℝ) ≤ 120) u
  have e : 0 < outerMass F + innerMass F := lt_of_lt_of_le (by norm_num) (welch_cyclic f)
  apply le_of_mul_le_mul_right _ (pow_pos e 2)
  cases b
  · have h := (blend_contrast f).trans (mul_le_mul_of_nonneg_left (arbitrary_variance f) t)
    norm_num only [limit,Bool.false_eq_true,ite_false]
    linarith only [h]
  have h := (blend_contrast f).trans (mul_le_mul_of_nonneg_left (balanced_variance f (g rfl)) t)
  norm_num only [limit,ite_true]
  linarith only [h]

assert_kernel_only gap

end
end TetraStereo.Clar.Affinity.Cyclic
