module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenPolicy

@[expose] public section

/-! # Bayes optimum for binary experiments with a finite cap -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {a b : ℝ} {k : ℕ} {x y : Result}

/-- Unnormalized correct-decision probability with prior weights a and b. -/
def correct (a b : ℝ) (x y : Result) := a * x.accept + b * (1-y.accept)

/-- Likelihood-ratio decision after exactly k independent reads. -/
def reward (P Q : K → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => max a b
  | k+1, a, b => ∑ z, reward P Q k (a * P z) (b * Q z)

theorem reward_ge (p : Distribution P) (q : Distribution Q) (k : ℕ) (a b : ℝ) :
    max a b ≤ reward P Q k a b := by
  induction k generalizing a b with
  | zero => exact le_rfl
  | succ k ih =>
    rw [reward,max_le_iff]
    constructor
    · apply le_trans _ (sum_le_sum fun z _ => (le_max_left _ _).trans (ih (a*P z) (b*Q z)))
      rw [←mul_sum,p.2,mul_one]
    apply le_trans _ (sum_le_sum fun z _ => (le_max_right _ _).trans (ih (a*P z) (b*Q z)))
    rw [←mul_sum,q.2,mul_one]

theorem correct_mix {A B : K → Result} (P : K → ℝ) (q : Distribution Q) (a b : ℝ) (c : ℕ) :
    correct a b (mix P A c) (mix Q B c) =
      ∑ z, correct (a * P z) (b * Q z) (A z) (B z) := by
  simp only [correct,mix,average,mul_sub,mul_one,sum_sub_distrib,
    sum_add_distrib,mul_assoc,←mul_sum,q.2]

theorem correct_random {A B : K → Result} (p : Distribution P) (a b : ℝ) :
    correct a b (mix P A 0) (mix P B 0) = ∑ z, P z * correct a b (A z) (B z) := by
  rw [correct_mix P p]
  refine sum_congr rfl fun z _ => ?_
  unfold correct
  ring

theorem Policy.optimal (p : Distribution P) (q : Distribution Q)
    (t : Policy P Q k x y) (a b : ℝ) :
    correct a b x y ≤ reward P Q k a b := by
  induction t generalizing a b with
  | stop k r lo hi =>
    apply le_trans _ (reward_ge p q k _ _)
    have s := mul_le_mul_of_nonneg_right (le_max_left a b) lo
    have u := mul_le_mul_of_nonneg_right (le_max_right a b) (sub_nonneg.mpr hi)
    simp only [correct]
    linarith only [s,u]
  | @random k S _ D d A B _ ih =>
    rw [correct_random d]
    exact average_le d (x := fun z => correct a b (A z) (B z)) (fun z => ih z _ _)
  | read _ ih =>
    rw [correct_mix P q,reward]
    exact sum_le_sum fun z _ => ih z _ _

assert_kernel_only Policy.optimal

end
end TetraStereo.Clar.Hidden
