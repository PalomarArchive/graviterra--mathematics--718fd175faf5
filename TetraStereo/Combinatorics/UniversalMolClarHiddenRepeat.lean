module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenPlay

@[expose] public section

/-! # Two-sided bounds on the number of repetitions of any one basis -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

def Enough (W : Bits I → Product.Row (Sites I)) (v w : Bits I → ℂ) (k : ℕ) : Prop :=
  ∃ x y, Repeat W v w k x y ∧ x.copies = (k:ℝ) ∧ y.copies = (k:ℝ) ∧ 2/3 ≤ success x y

theorem affinity_ge (P Q : Bits I → ℝ) : 0 ≤ affinity P Q :=
  sum_nonneg fun _ _ => geom_ge _ _

private theorem moderate {δ : ℝ} (h : 0 ≤ δ) (d : δ ≤ 1)
    (w : 1/2 ≤ (k:ℝ)*δ) : (1-δ)^k ≤ 2/3 := by
  have u := one_add_mul_le_pow (show -2 ≤ δ by linarith) k
  have p := pow_nonneg (sub_nonneg.mpr d) k
  have g : (1-δ)^k * (1 + (k:ℝ)*δ) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left u p).trans
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr d) (by positivity)) (by nlinarith)
  linarith only [g,mul_le_mul_of_nonneg_left w p]

variable {W : Bits I → Product.Row (Sites I)}

theorem enough (basis : Product.Basis W)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (h : 1/2 ≤ (k:ℝ) * (1 - affinity (seen W v) (seen W w))) : Enough W v w k := by
  obtain ⟨a,b,t,r,s,u⟩ := play basis hv hw k 1 1 (by norm_num) (by norm_num)
  refine ⟨a,b,t,r,s,?_⟩
  simp only [geom,Real.sqrt_one,one_mul] at u
  have e := rootLoss_ge (seen W v) (seen W w)
  rw [rootLoss_eq (seen_dist basis hv) (seen_dist basis hw)] at e
  have j := moderate (by linarith) (sub_le_self 1 (affinity_ge _ _)) h
  rw [sub_sub_cancel] at j
  unfold success
  linarith

theorem Repeat.common (basis : Product.Basis W)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (t : Repeat W v w k x y) : CommonBudget (1-affinity (seen W v) (seen W w)) k x y := by
  have p := seen_dist basis hv
  have q := seen_dist basis hw
  have u := rootLoss_ge (seen W v) (seen W w)
  rw [rootLoss_eq p q] at u
  have h : 0 ≤ 1 - affinity (seen W v) (seen W w) := by linarith
  have d := sub_le_self 1 (affinity_ge (seen W v) (seen W w))
  induction t with
  | stop a lo hi => exact common_stop h d _ a lo hi
  | more _ ih => exact common_step p q h d (by simp) (by simp) ih

theorem needed (basis : Product.Basis W)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (h : Enough W v w k) :
    affinity (seen W v) (seen W w)^k ≤ Real.sqrt (8/9) ∧
      1 - Real.sqrt (8/9) ≤ (k:ℝ) * (1 - affinity (seen W v) (seen W w)) := by
  obtain ⟨x,y,t,f,g,s⟩ := h
  have j := ((t.common basis hv hw).limits s)
  rwa [sub_sub_cancel,f,g,geom,Real.mul_self_sqrt (by positivity),mul_comm _ (k:ℝ)] at j

assert_kernel_only enough
assert_kernel_only needed

end
end TetraStereo.Clar.Hidden
