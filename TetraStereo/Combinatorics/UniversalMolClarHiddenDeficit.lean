module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenMasks

@[expose] public section

/-! # A linear expected-copy bound for one-sided Hellinger loss -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {A B : K → Result} {k c : ℕ} {δ : ℝ}

structure OneBudget (δ : ℝ) (k : ℕ) (x y : Result) : Prop where
  left : Proper k x
  right : Proper k y
  bound : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    deficit (a * x.accept) (b * y.accept) ≤ deficit a b + a * (2*δ) * x.copies

theorem one_stop (δ : ℝ) (k : ℕ) (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    OneBudget δ k ⟨u,0⟩ ⟨u,0⟩ := by
  have ok : Proper k ⟨u,0⟩ := ⟨lo,hi,le_rfl,Nat.cast_nonneg _⟩
  refine ⟨ok,ok,?_⟩
  intro a b _ _
  simp only [mul_zero,add_zero,mul_comm a u,mul_comm b u,deficit_mul lo]
  exact mul_le_of_le_one_left (deficit_ge _ _) hi

theorem one_step (p : Distribution P) (q : Distribution Q) (v : rootLoss P Q ≤ 2*δ*c)
    (ih : ∀ z, OneBudget δ k (A z) (B z)) : OneBudget δ (k+c) (mix P A c) (mix Q B c) := by
  refine ⟨mix_proper p (fun z => (ih z).left) c,mix_proper q (fun z => (ih z).right) c,?_⟩
  intro a b ha hb
  have u (z) : 0 ≤ a * P z := mul_nonneg ha (p.1 z)
  have w (z) : 0 ≤ b * Q z := mul_nonneg hb (q.1 z)
  have e := deficit_sum
    (fun z => mul_nonneg (u z) (ih z).left.lower)
    (fun z => mul_nonneg (w z) (ih z).right.lower)
  have t := e.trans (sum_le_sum fun z _ => (ih z).bound _ _ (u z) (w z))
  rw [sum_add_distrib] at t
  have d := deficit_step p q ha hb
  let T := average P (fun z => (A z).copies)
  have g : (∑ z, a * P z * (2 * δ) * (A z).copies) = a * (2*δ) * T := by
    unfold T average
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [g] at t
  refine (le_trans ?_ (t.trans (add_le_add d le_rfl))).trans ?_
  · simp only [mix,average,mul_assoc,←mul_sum,le_refl]
  change _ ≤ deficit a b + a * (2*δ) * (c + T)
  linarith only [mul_le_mul_of_nonneg_left v ha]

assert_kernel_only one_step

end
end TetraStereo.Clar.Hidden
