module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCommon

@[expose] public section

/-! # Testing error against the Hellinger affinity of both final outcomes -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

theorem Plan.common (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    {δ : ℝ} (h : 0 ≤ δ) (d : δ ≤ 1)
    (bound : ∀ W, Permit E m W → rootLoss (seen W v) (seen W w) ≤ 2*δ)
    (t : Plan E m v w k x y) : CommonBudget δ k x y := by
  induction t with
  | stop k p lo hi => exact common_stop h d k p lo hi
  | random P p _ ih =>
    have e : affinity P P = 1 := by simp [affinity,fun z => Real.mul_self_sqrt (p.1 z),p.2]
    exact common_step (c := 0) p p h d (by simp [e]) (by simp [e]) ih
  | basis W p _ ih =>
    have r := seen_dist p.basis hv
    have s := seen_dist p.basis hw
    have e := bound W p
    rw [rootLoss_eq r s] at e
    have j : 1 - δ ≤ affinity (seen W v) (seen W w) := by linarith
    exact common_step r s h d (by simpa using j) (by simpa using j) ih

theorem signal_sq (a : Proper k x) (b : Proper k y) :
    signal x y ^ 2 + (x.accept - y.accept)^2 ≤ 1 := by
  have e : signal x y ^ 2 + (x.accept - y.accept)^2 +
      (geom x.accept (1-x.accept) - geom y.accept (1-y.accept))^2 = 1 := by
    simp only [signal,geom,add_sq,sub_sq,mul_pow,Real.sq_sqrt a.lower,Real.sq_sqrt b.lower,
      Real.sq_sqrt (sub_nonneg.mpr a.upper),Real.sq_sqrt (sub_nonneg.mpr b.upper)]
    ring
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) e.le

theorem CommonBudget.limits {δ : ℝ} (h : CommonBudget δ k x y) (s : 2/3 ≤ success x y) :
    (1-δ)^k ≤ Real.sqrt (8/9) ∧
    1 - Real.sqrt (8/9) ≤ δ * geom x.copies y.copies := by
  unfold success at s
  have d : signal x y ≤ Real.sqrt (8/9) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    have m : 1/3 ≤ x.accept - y.accept := by linarith
    linarith [signal_sq h.left h.right,pow_le_pow_left₀ (by norm_num) m 2]
  exact ⟨h.cap.trans d,by linarith [h.common]⟩

assert_kernel_only Plan.common
assert_kernel_only CommonBudget.limits

end
end TetraStereo.Clar.Hidden
