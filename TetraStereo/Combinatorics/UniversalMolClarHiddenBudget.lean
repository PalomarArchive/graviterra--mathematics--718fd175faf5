module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenClassical

@[expose] public section

/-! # Testing bounds propagated through a fresh branch -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {k c : ℕ} {δ : ℝ}

structure Budget (δ : ℝ) (k : ℕ) (a b : Result) : Prop where
  left : Proper k a
  right : Proper k b
  exact_cost : (1-δ)^k ≤ 1-a.accept+b.accept
  expected_left : 1-δ*a.copies ≤ 1-a.accept+b.accept
  expected_right : 1-δ*b.copies ≤ 1-a.accept+b.accept

theorem expectation_step (p : Distribution P) (q : Distribution Q)
    (d : 0 ≤ δ) (v : variation P Q ≤ δ * c) {T : K → ℝ} {C : K → ℝ} {D : K → Result}
    (ct : ∀ z, min (P z) (Q z) ≤ C z) (paid : ∀ z, 0 ≤ (D z).copies)
    (bound : ∀ z, 1 - δ * (D z).copies ≤ T z) :
    1 - δ * (mix C D c).copies ≤ ∑ z, min (P z) (Q z) * T z := by
  calc
    _ ≤ (∑ z, min (P z) (Q z)) - δ * average C (fun z => (D z).copies) := by
      rw [overlap_mass p q]
      simp only [mix]
      linarith
    _ ≤ _ := by
      rw [average,mul_sum,←sum_sub_distrib]
      refine sum_le_sum fun z _ => ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left (bound z) (le_min (p.1 z) (q.1 z)))
      have t := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ct z) (paid z)) d
      linarith

theorem combine (p : Distribution P) (q : Distribution Q)
    (d : 0 ≤ δ) (e : δ ≤ 1) (v : variation P Q ≤ δ * c)
    (w : (1-δ)^c ≤ 1 - variation P Q)
    {A B : K → Result} (h : ∀ z, Budget δ k (A z) (B z)) :
    Budget δ (k+c) (mix P A c) (mix Q B c) := by
  have lower := common_bound (Q := Q) p (fun z => (h z).left) (fun z => (h z).right) c
  refine ⟨mix_proper p (fun z => (h z).left) c,mix_proper q (fun z => (h z).right) c,?_,
    le_trans ?_ lower,le_trans ?_ lower⟩
  · rw [pow_add,mul_comm]
    apply le_trans _ lower
    apply le_trans (mul_le_mul_of_nonneg_right w (pow_nonneg (sub_nonneg.mpr e) k))
    rw [←overlap_mass p q,sum_mul]
    exact sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (h z).exact_cost (le_min (p.1 z) (q.1 z))
  · exact expectation_step p q d v (fun _ => min_le_left _ _)
      (fun z => (h z).left.paid) (fun z => (h z).expected_left)
  exact expectation_step p q d v (fun _ => min_le_right _ _)
    (fun z => (h z).right.paid) (fun z => (h z).expected_right)

theorem observe_step (p : Distribution P) (q : Distribution Q)
    (d : 0 ≤ δ) (e : δ ≤ 1) (v : variation P Q ≤ δ)
    {A B : K → Result} (h : ∀ z, Budget δ k (A z) (B z)) :
    Budget δ (k+1) (mix P A 1) (mix Q B 1) :=
  combine p q d e (by simpa using v) (by rw [pow_one];linarith) h

theorem random_step (p : Distribution P) (d : 0 ≤ δ) (e : δ ≤ 1)
    {A B : K → Result} (h : ∀ z, Budget δ k (A z) (B z)) :
    Budget δ k (mix P A 0) (mix P B 0) :=
  combine (c := 0) p p d e (by simp [variation]) (by simp [variation]) h

assert_kernel_only combine
assert_kernel_only random_step

end
end TetraStereo.Clar.Hidden
