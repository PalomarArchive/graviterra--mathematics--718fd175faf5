module

public import TetraStereo.Combinatorics.UniversalMolClarSupportRotation

@[expose] public section

/-! # An exact support test using two common settings

The matrix with columns the positive and negative X eigenvectors
turns the collective X equation into a pointwise zero-magnetization
test. On a total singlet the same conclusion follows from the support
of the computational probabilities alone.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

def xGate := rot (-1)

theorem gate_det : det xGate = 1 := by norm_num [det,xGate,rot,Dimer.d_sq]
theorem gate_ortho : Ortho xGate 1 := by
  refine ⟨one_ne_zero,?_⟩
  funext i j
  cases i <;> cases j <;> norm_num [xGate,pull,form,eye,rot,scaled,Dimer.d_sq]

theorem gate_axis : pull xGate (pauli Z) = pauli X := by
  funext i j
  cases i <;> cases j <;> norm_num [xGate,pull,form,pauli,entry,sign,rot,Dimer.d_sq]

theorem gate_toggle (a b : Bool) :
    xGate (!a) b = parity b * xGate a b := by
  cases a <;> cases b <;> simp [xGate,rot,parity]

variable {V : Type*} [Fintype V] {E : V → V → Prop} {x : Spin V} {f : Spin V → ℂ}

def magnet (x : Spin V) := ∑ i, parity (x i)

theorem Admissible.balanced (h : Admissible E univ x) : magnet x = 0 := by
  obtain ⟨p,hp,hx⟩ := h
  have inv : Function.Involutive p := fun i => (hp i (mem_univ _)).2.2
  let e : Equiv.Perm V := ⟨p,p,inv,inv⟩
  have t : ∑ i, parity (x (p i)) = magnet x :=
    Equiv.sum_comp e (fun i => parity (x i))
  have z : magnet x + magnet x = 0 := by
    conv_lhs => rhs; rw [← t]
    rw [magnet,← sum_add_distrib]
    exact sum_eq_zero fun i m => parity_cancel _ _ (hx i m)
  exact (add_self_eq_zero.mp z)

variable [DecidableEq V]

def inX (f : Spin V → ℂ) := lift (power V xGate) f

def Xcheck (f : Spin V → ℂ) :=
  ∀ x, inX f x ≠ 0 → magnet x = 0

theorem inX_zero (h : inX f = 0) : f = 0 := by
  have o : Ortho (power V xGate) 1 := by
    simpa using (ortho_power (J := V) gate_ortho)
  have eq := encode_twice (power V xGate) (decode (power V xGate) 1) (vector f)
  rw [inverse o,encode_eye] at eq
  have id : lift (decode (power V xGate) 1) (inX f) = f :=
    funext fun x => congrFun (congrFun eq x) 0
  rw [← id,h]
  funext y
  simp [lift]

theorem matrix_toggle (i : V) (x y : Spin V) :
    power V xGate (flipAt i x) y = parity (y i) * power V xGate x y := by
  simp only [power,tens]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
    (fun j => xGate (x j) (y j)) (mem_univ i),flip_here,gate_toggle,mul_assoc]
  have e : ∏ j ∈ univ.erase i, xGate (flipAt i x j) (y j) =
      ∏ j ∈ univ.erase i, xGate (x j) (y j) := by
    exact prod_congr rfl fun j hj => by rw [flip_away (mem_erase.mp hj).1]
  rw [e]

theorem inX_collective (f : Spin V → ℂ) (y : Spin V) :
    inX (collective univ f) y = magnet y * inX f y := by
  simp only [inX,lift,collective,magnet,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_flip i (fun x => f (flipAt i x) * power V xGate x y),mul_sum]
  exact sum_congr rfl fun x _ => by rw [flip_twice,matrix_toggle,mul_left_comm]

theorem collective_iff : collective univ f = 0 ↔ Xcheck f := by
  constructor
  · intro h x n
    have t := inX_collective f x
    rw [h,show inX (0 : Spin V → ℂ) x = 0 by simp [inX,lift]] at t
    exact (mul_eq_zero.mp t.symm).resolve_right n
  · intro h
    apply inX_zero
    funext x
    rw [inX_collective,Pi.zero_apply]
    by_cases n : inX f x = 0
    · rw [n,mul_zero]
    · rw [h x n,zero_mul]

theorem Invariant.check (h : Invariant f) (s : Supported E univ f) : Xcheck f := by
  intro x n
  rw [inX,h _ gate_det gate_ortho] at n
  exact (s x n).balanced

/-- All common-Z probabilities plus a total singlet promise suffice. -/
theorem singlet_support (d : TwoDegenerate E) :
    f ∈ span E univ ↔ Invariant f ∧ Supported E univ f := by
  refine ⟨fun h => ⟨member_invariant h,member_support h⟩,?_⟩
  rintro ⟨h,s⟩
  exact (support_iff d).mpr ⟨s,collective_iff.mpr (h.check s)⟩

/-- With both common settings the spin promise can be dropped. -/
theorem support_test (d : TwoDegenerate E) :
    f ∈ span E univ ↔ Supported E univ f ∧ Xcheck f := by
  rw [support_iff d,collective_iff]

assert_kernel_only gate_axis
assert_kernel_only collective_iff
assert_kernel_only singlet_support
assert_kernel_only support_test
end
end TetraStereo.Clar.Support
