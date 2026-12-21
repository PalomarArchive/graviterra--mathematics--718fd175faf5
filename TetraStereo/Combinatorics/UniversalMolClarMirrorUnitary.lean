module

public import TetraStereo.Combinatorics.UniversalMolClarProductLab
public import TetraStereo.Combinatorics.UniversalMolClarFourInteger

@[expose] public section

/-! # Square spin analysis maps with the input index first -/
namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H J : Type*} [Fintype H] [Fintype J]

def adj (U : Obs H) := decode U 1
omit [Fintype H] in
theorem star (U : Obs H) (i j : H) : adj U i j = conj (U j i) := by simp [adj,decode]
omit [Fintype H] in
theorem twice (U : Obs H) : adj (adj U) = U := by
  funext i j
  simp [star]
theorem comp (U V : Obs H) : adj (compose U V) = compose (adj V) (adj U) := by
  funext i j
  simp [star,compose,lift,map_sum,mul_comm]

def Unitary (U : Obs H) : Prop := compose U (adj U) = eye

theorem reverse {U V : Obs H} (h : compose U V = eye) : compose V U = eye := by
  have m : Matrix.of U * Matrix.of V = (1 : Matrix H H ℂ) := by
    ext i j
    have f := congrFun (congrFun h i) j
    simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,compose,lift,eye] using f
  have g := mul_eq_one_comm.mp m
  funext i j
  simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,compose,lift,eye] using congrFun (congrFun g i) j

variable {U V : Obs H}
theorem Unitary.rev (h : Unitary U) : compose (adj U) U = eye := reverse h
theorem Unitary.back (h : Unitary U) : Unitary (adj U) := by
  rw [Unitary,twice];exact h.rev
theorem Unitary.then_apply (h : Unitary U) (g : Unitary V) : Unitary (compose U V) := by
  unfold Unitary
  rw [comp,compose_assoc,←compose_assoc V,g,left_id]
  exact h
theorem Unitary.orthogonal (h : Unitary U) : Ortho U 1 := by
  refine ⟨one_ne_zero,?_⟩
  funext i j
  have e := congrFun (congrFun h j) i
  simpa only [compose,lift,star,pull,form_eye,scaled,one_mul,eye,eq_comm,mul_comm] using e
theorem Unitary.restore (h : Unitary U) (f : H → ℂ) : lift (adj U) (lift U f) = f := by
  rw [lift_twice,h,lift_eye]

variable [DecidableEq J]
omit [Fintype H] [DecidableEq J] in
theorem tensor_adj (B : J → Obs H) : adj (tens B) = tens (fun j => adj (B j)) := by
  funext i j
  simp only [star,tens,map_prod]

theorem tensor (B : J → Obs H) (h : ∀ j, Unitary (B j)) : Unitary (tens B) := by
  rw [Unitary,tensor_adj,compose_tens]
  change tens (fun j => compose (B j) (adj (B j))) = eye
  unfold Unitary at h
  simp_rw [h,tens_eye]

assert_kernel_only Unitary.orthogonal
assert_kernel_only Unitary.restore
assert_kernel_only tensor
end
end TetraStereo.Clar.Mirror
