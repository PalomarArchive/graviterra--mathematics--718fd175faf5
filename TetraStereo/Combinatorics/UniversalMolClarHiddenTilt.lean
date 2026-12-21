module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenDeficit

@[expose] public section

/-! # A three-quarter tilt converts the signal into expected copy cost -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

private theorem tilt : Real.sqrt (9/16) = 3/4 := by
  rw [show (9/16:ℝ) = (3/4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem tilt_min {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (e : y ≤ x) :
    (7/16)*(x-y) ≤ deficit x ((9/16)*y) := by
  have z : (9/16)*y ≤ x := (mul_le_of_le_one_left b (by norm_num)).trans e
  rw [deficit,max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt z)),Real.sqrt_mul (by norm_num),tilt]
  nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b,
    sq_nonneg ((3/4:ℝ)*Real.sqrt x - Real.sqrt y)]

theorem OneBudget.signal {δ : ℝ} {k : ℕ} {x y : Result} (h : OneBudget δ k x y)
    (s : 2/3 ≤ success x y) : 1/24 ≤ δ * x.copies := by
  unfold success at s
  have a := h.bound 1 (9/16) (by norm_num) (by norm_num)
  have i : deficit 1 (9/16) = 1/16 := by rw [deficit,tilt];norm_num
  rw [i,one_mul] at a
  have m := tilt_min h.left.lower h.right.lower (by linarith)
  linarith

theorem Plan.one (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    {δ : ℝ} (bound : ∀ W, Permit E m W → rootLoss (seen W v) (seen W w) ≤ 2*δ)
    (t : Plan E m v w k x y) : OneBudget δ k x y := by
  induction t with
  | stop k p lo hi => exact one_stop δ k p lo hi
  | random P p _ ih => exact one_step (c := 0) p p (by simp) ih
  | basis W p _ ih =>
    exact one_step (seen_dist p.basis hv) (seen_dist p.basis hw)
      (by simpa using bound W p) ih

theorem Plan.both (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    {δ : ℝ} (bound : ∀ W, Permit E m W → rootLoss (seen W v) (seen W w) ≤ 2*δ)
    (t : Plan E m v w k x y) (s : 2/3 ≤ success x y) :
    1/24 ≤ δ * x.copies ∧ 1/24 ≤ δ * y.copies := by
  refine ⟨(t.one hv hw bound).signal s,?_⟩
  have b := (t.reverse hv hw).one hw hv (δ := δ)
    (fun W p => by rw [rootLoss_swap];exact bound W p)
  exact b.signal (by simp only [success,Result.flip] at s ⊢;linarith)

assert_kernel_only Plan.both

end
end TetraStereo.Clar.Hidden
