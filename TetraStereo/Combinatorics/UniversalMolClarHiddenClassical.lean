module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCoarse

@[expose] public section

/-! # Finite tests, expected sample counts and common probability mass -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {k : ℕ}

/-- A binary test is summarized by its acceptance probability and its
expected cost under one of the two hypotheses. -/
structure Result where
  accept : ℝ
  copies : ℝ

def average (P : K → ℝ) (x : K → ℝ) := ∑ z, P z * x z

def mix (P : K → ℝ) (A : K → Result) (cost : ℕ) : Result :=
  ⟨average P (fun z => (A z).accept), cost + average P (fun z => (A z).copies)⟩

structure Proper (k : ℕ) (x : Result) : Prop where
  lower : 0 ≤ x.accept
  upper : x.accept ≤ 1
  paid : 0 ≤ x.copies
  budget : x.copies ≤ k

theorem average_ge (p : Distribution P) {x : K → ℝ}
    (h : ∀ z, 0 ≤ x z) : 0 ≤ average P x :=
  sum_nonneg fun z _ => mul_nonneg (p.1 z) (h z)

theorem average_le (p : Distribution P) {x : K → ℝ}
    {r : ℝ} (h : ∀ z, x z ≤ r) : average P x ≤ r := by
  apply (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (p.1 z)).trans_eq
  rw [←sum_mul,p.2,one_mul]

theorem mix_proper (p : Distribution P) {A : K → Result}
    (h : ∀ z, Proper k (A z)) (c : ℕ) : Proper (k+c) (mix P A c) := by
  refine ⟨average_ge p (fun z => (h z).lower),average_le p (fun z => (h z).upper),
    add_nonneg (Nat.cast_nonneg _) (average_ge p (fun z => (h z).paid)),?_⟩
  simp only [mix,Nat.cast_add]
  rw [add_comm]
  exact add_le_add_left (average_le p (fun z => (h z).budget)) _

theorem overlap_mass (p : Distribution P) (q : Distribution Q) :
    (∑ z, min (P z) (Q z)) = 1 - variation P Q := by
  have e (a b : ℝ) : min a b = a/2 + b/2 - |a-b|/2 := by
    rcases le_total a b with t|t
    · rw [min_eq_left t,abs_of_nonpos (sub_nonpos.mpr t)]
      ring
    rw [min_eq_right t,abs_of_nonneg (sub_nonneg.mpr t)]
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib,←sum_div,p.2,q.2,variation]
  ring

theorem common_bound (p : Distribution P)
    {A B : K → Result} (a : ∀ z, Proper k (A z)) (b : ∀ z, Proper k (B z)) (c : ℕ) :
    (∑ z, min (P z) (Q z) * (1 - (A z).accept + (B z).accept)) ≤
      1 - (mix P A c).accept + (mix Q B c).accept := by
  calc
    _ ≤ ∑ z, (P z * (1 - (A z).accept) + Q z * (B z).accept) := by
      apply sum_le_sum
      intro z _
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (a z).upper))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (b z).lower)
    _ = _ := by simp only [mix,average,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,p.2]

assert_kernel_only common_bound

end
end TetraStereo.Clar.Hidden
