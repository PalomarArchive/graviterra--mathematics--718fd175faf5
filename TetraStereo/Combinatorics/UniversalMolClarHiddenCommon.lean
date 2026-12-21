module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTransfer

@[expose] public section

/-! # Multiplicative signal and geometric-mean sample bounds -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {A B : K → Result} {k c : ℕ} {δ : ℝ}

structure CommonBudget (δ : ℝ) (k : ℕ) (x y : Result) : Prop where
  left : Proper k x
  right : Proper k y
  cap : (1-δ)^k ≤ signal x y
  common : 1 - δ * geom x.copies y.copies ≤ signal x y

theorem common_stop (h : 0 ≤ δ) (d : δ ≤ 1)
    (k : ℕ) (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    CommonBudget δ k ⟨u,0⟩ ⟨u,0⟩ := by
  have ok : Proper k ⟨u,0⟩ := ⟨lo,hi,le_rfl,Nat.cast_nonneg _⟩
  have m : signal ⟨u,0⟩ ⟨u,0⟩ = 1 := by
    simp [signal,geom,Real.mul_self_sqrt lo,Real.mul_self_sqrt (sub_nonneg.mpr hi)]
  refine ⟨ok,ok,?_,?_⟩
  · rw [m]
    exact pow_le_one₀ (sub_nonneg.mpr d) (sub_le_self _ h)
  rw [m]
  exact sub_le_self _ (mul_nonneg h (geom_ge _ _))

theorem common_step (p : Distribution P) (q : Distribution Q)
    (h : 0 ≤ δ) (d : δ ≤ 1) (v : (1-δ)^c ≤ affinity P Q) (u : 1 - δ * c ≤ affinity P Q)
    (ih : ∀ z, CommonBudget δ k (A z) (B z)) :
    CommonBudget δ (k+c) (mix P A c) (mix Q B c) := by
  have a := fun z => (ih z).left
  have b := fun z => (ih z).right
  have s := coarse_signal p q a b c
  refine ⟨mix_proper p a c,mix_proper q b c,?_,?_⟩
  · apply le_trans _ s
    have e := sum_le_sum (s := univ) fun z _ =>
      mul_le_mul_of_nonneg_left (ih z).cap (geom_ge (P z) (Q z))
    rw [←sum_mul] at e
    rw [pow_add,mul_comm]
    exact (mul_le_mul_of_nonneg_right v (pow_nonneg (sub_nonneg.mpr d) _)).trans e
  apply le_trans _ s
  have e := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (ih z).common (geom_ge (P z) (Q z))
  have r := mul_le_mul_of_nonneg_left (coarse_cost p q a b c) h
  have iden (i) : geom (P i) (Q i) * (1 - δ * geom (A i).copies (B i).copies) =
      geom (P i) (Q i) - δ * (geom (P i) (Q i) * geom (A i).copies (B i).copies) := by ring
  simp only [iden,sum_sub_distrib,←mul_sum] at e
  change 1 - δ * c ≤ ∑ i, geom (P i) (Q i) at u
  exact le_trans (by linarith only [u,r]) e

assert_kernel_only common_step

end
end TetraStereo.Clar.Hidden
