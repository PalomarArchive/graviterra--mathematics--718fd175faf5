module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityUniform

@[expose] public section

/-! # Weighted finite sums and a weighted Cauchy bound -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

def ex (p g : A → ℝ) := ∑ x, p x * g x

theorem ex_mono {p g h : A → ℝ} (n : ∀ a, 0 ≤ p a) (u : ∀ a, g a ≤ h a) :
    ex p g ≤ ex p h :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (u a) (n a)

theorem ex_add (p g h : A → ℝ) :
    ex p (fun a => g a + h a) = ex p g + ex p h := by
  simp only [ex,mul_add,sum_add_distrib]

theorem ex_sub (p g h : A → ℝ) :
    ex p (fun a => g a - h a) = ex p g - ex p h := by
  simp only [ex,mul_sub,sum_sub_distrib]

theorem ex_right (p g : A → ℝ) (c : ℝ) :
    ex p (fun a => g a * c) = ex p g * c := by
  simp only [ex,←mul_assoc,←sum_mul]

theorem ex_left (p : A → ℝ) (c : ℝ) (g : A → ℝ) :
    ex p (fun a => c * g a) = c * ex p g := by
  simp only [ex,mul_sum,mul_left_comm _ c]

theorem ex_const {p : A → ℝ} (u : ∑ a, p a = 1) (c : ℝ) :
    ex p (fun _ => c) = c := by rw [ex,←sum_mul,u,one_mul]

theorem ex_sq {p : A → ℝ} (n : ∀ a, 0 ≤ p a) (g : A → ℝ) :
    0 ≤ ex p (fun a => g a ^ 2) :=
  sum_nonneg fun a _ => mul_nonneg (n a) (sq_nonneg _)

theorem ex_cs {p : A → ℝ} (n : ∀ a, 0 ≤ p a) (g h : A → ℝ) :
    ex p (fun a => g a * h a) ≤
    Real.sqrt (ex p (fun a => g a ^ 2)) * Real.sqrt (ex p (fun a => h a ^ 2)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (ex_sq n _),Real.sq_sqrt (ex_sq n _)]
  have t := sum_mul_sq_le_sq_mul_sq univ (fun a => Real.sqrt (p a) * g a)
    (fun a => Real.sqrt (p a) * h a)
  have e (a) : Real.sqrt (p a) * g a * (Real.sqrt (p a) * h a) = p a * (g a * h a) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (n a)]
  simpa only [ex,e,mul_pow,Real.sq_sqrt (n _)] using t

def duo (p : A → ℝ) (q : B → ℝ) (g : A → B → ℝ) :=
  ex p (fun a => ex q (g a))

theorem duo_comm (p : A → ℝ) (q : B → ℝ) (g : A → B → ℝ) :
    duo p q g = duo q p (fun b a => g a b) := by
  simp only [duo,ex,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

assert_kernel_only ex_cs

end
end TetraStereo.Clar.Affinity.Cyclic
