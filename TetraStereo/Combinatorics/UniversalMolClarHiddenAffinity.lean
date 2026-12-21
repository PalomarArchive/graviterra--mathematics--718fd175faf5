module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenOneSide

@[expose] public section

/-! # Weighted Hellinger loss of a fresh observation -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {a b : ℝ}

def affinity (P Q : K → ℝ) := ∑ z, Real.sqrt (P z) * Real.sqrt (Q z)

theorem rootLoss_ge (P Q : K → ℝ) : 0 ≤ rootLoss P Q := sum_nonneg (fun _ _ => sq_nonneg _)

theorem rootLoss_swap (P Q : K → ℝ) : rootLoss P Q = rootLoss Q P :=
  sum_congr rfl fun _ _ => sub_sq_comm _ _

@[simp] theorem rootLoss_self (P : K → ℝ) : rootLoss P P = 0 := by simp [rootLoss]

theorem weighted_loss (p : Distribution P) (q : Distribution Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rootLoss (fun z => a * P z) (fun z => b * Q z) =
      a + b - 2 * (Real.sqrt a * Real.sqrt b) * affinity P Q := by
  have d (z) : (Real.sqrt (a * P z) - Real.sqrt (b * Q z)) ^ 2 =
      (a * P z + b * Q z) - 2 * (Real.sqrt a * Real.sqrt b) *
        (Real.sqrt (P z) * Real.sqrt (Q z)) := by
    rw [sub_sq,Real.sq_sqrt (mul_nonneg ha (p.1 z)), Real.sq_sqrt (mul_nonneg hb (q.1 z)),
      Real.sqrt_mul ha,Real.sqrt_mul hb]
    ring
  simp only [rootLoss,d,sum_sub_distrib,sum_add_distrib,←mul_sum,p.2,q.2,mul_one,affinity]

theorem rootLoss_eq (p : Distribution P) (q : Distribution Q) :
    rootLoss P Q = 2 - 2 * affinity P Q := by
  simpa only [one_mul,mul_one,Real.sqrt_one,one_add_one_eq_two] using
    weighted_loss p q (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)

theorem rootLoss_step (p : Distribution P) (q : Distribution Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rootLoss (fun z => a * P z) (fun z => b * Q z) =
      (Real.sqrt a - Real.sqrt b)^2 + (Real.sqrt a * Real.sqrt b) * rootLoss P Q := by
  rw [weighted_loss p q ha hb,rootLoss_eq p q,sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

theorem deficit_step (p : Distribution P) (q : Distribution Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ z, deficit (a * P z) (b * Q z)) ≤ deficit a b + a * rootLoss P Q := by
  rcases le_total a b with e|e
  · have d (z) : deficit (a*P z) (b*Q z) ≤ a * (Real.sqrt (P z) - Real.sqrt (Q z)) ^ 2 := by
      apply (deficit_mono (mul_le_mul_of_nonneg_right e (q.1 z))).trans
      rw [deficit_mul ha]
      exact mul_le_mul_of_nonneg_left (deficit_le _ _) ha
    apply le_add_of_nonneg_of_le (deficit_ge _ _)
    rw [rootLoss,mul_sum]
    exact sum_le_sum fun z _ => d z
  refine (sum_le_sum fun z _ => deficit_le (a*P z) (b*Q z)).trans ?_
  rw [←rootLoss,rootLoss_step p q ha hb,deficit,max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt e))]
  have k : Real.sqrt a * Real.sqrt b ≤ a := by
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt ha)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right k (rootLoss_ge _ _))

assert_kernel_only deficit_step

end
end TetraStereo.Clar.Hidden
