module

public import TetraStereo.Combinatorics.UniversalMolClarLogical

@[expose] public section

/-! # The six-spin code and its four representative observables

The six positions are numbered in cyclic order. The first spin
is the least significant bit in the finite integer certificates.
The columns A and (4B-A)/√15 have squared norm eight.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

def action (a : Letter) (x : Bool) : Bool :=
  match a with
  | X | Y => !x
  | _ => x

def phase (a : Letter) (x : Bool) : ℂ := entry x (action a x) a

variable {U : Type*} [Fintype U]
def flipWord (w : Word U) (x : Spin U) : Spin U := fun i => action (w i) (x i)
def coeff (w : Word U) (x : Spin U) : ℂ := ∏ i, phase (w i) (x i)

theorem monomial_pauli (w : Word U) (x y : Spin U) :
    matrix w x y = if y = flipWord w x then coeff w x else 0 := by
  by_cases h : y = flipWord w x
  · rw [ite_eq_left h,h];rfl
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    simp only [flipWord] at hi
    simp only [Function.comp_apply,pauli]
    cases e : w i <;> cases b : x i <;> cases d : y i <;> simp_all [action,entry]

variable [DecidableEq U]

theorem form_pauli (w : Word U) (a b : Spin U → ℂ) :
    form a b (matrix w) = ∑ x, conj (a x) * b (flipWord w x) * coeff w x := by
  simp [form,monomial_pauli]

namespace Ring
abbrev Site := Fin 6
abbrev State := Spin Site

def bits (n : Fin 64) : State := fun i => n.val.testBit i.val
def number (x : State) : ℕ :=
  (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat + 8*(x 3).toNat + 16*(x 4).toNat + 32*(x 5).toNat

theorem bits_ok : ∀ n, number (bits n) = n.val := by decide +kernel

def enumerator : Fin 64 ≃ State := Equiv.ofBijective bits (by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    apply Fin.ext
    rw [← bits_ok,← bits_ok,h]
  · simp [State,Spin,Site])

theorem on_bits {p : State → Prop} (h : ∀ n, p (bits n)) : ∀ x, p x := by
  intro x
  obtain ⟨n,rfl⟩ := enumerator.surjective x
  exact h n

def sgn (b : Bool) : ℤ := if b then -1 else 1
def singlet (a b : Bool) : ℤ := if a = b then 0 else sgn a
def A (x : State) := singlet (x 0) (x 1) * singlet (x 2) (x 3) * singlet (x 4) (x 5)
def B (x : State) := singlet (x 0) (x 5) * singlet (x 2) (x 1) * singlet (x 4) (x 3)
def raw (a : Bool) (x : State) := if a then 4 * B x - A x else A x
def root : ℂ := (Real.sqrt 15 : ℂ)⁻¹
def adjust (a : Bool) : ℂ := if a then root else 1
def V : Code Bool State := fun a x => adjust a * (raw a x : ℂ)

theorem root_sq : root * root = (15 : ℂ)⁻¹ := by
  rw [root,← mul_inv,← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem root_ne : root ≠ 0 :=
  left_ne_zero_of_mul (root_sq ▸ (by norm_num : (15 : ℂ)⁻¹ ≠ 0) : root * root ≠ 0)

@[simp] theorem adjust_real (a : Bool) : conj (adjust a) = adjust a := by
  cases a <;> simp [adjust,root]
theorem is_real (a : Bool) : RealVec (V a) := by intro x; simp [V]

def ZZ (i j : Site) : Word Site := fun k => if k = i ∨ k = j then Z else one
def XYZ : Word Site := fun k => if k = 0 then X else if k = 1 then Y else if k = 2 then Z else one

def sample (l : Fin 4) : Word Site :=
  ![fun _ => one, ZZ 0 1, ZZ 1 2, XYZ] l
def iphase (l : Fin 4) : ℂ := if l = 3 then Complex.I else 1
def signAt (l : Fin 4) (x : State) : ℤ :=
  ![1, sgn (x 0) * sgn (x 1), sgn (x 1) * sgn (x 2), -(sgn (x 1) * sgn (x 2))] l

theorem coeff_sample (l : Fin 4) (x : State) :
    coeff (sample l) x = iphase l * signAt l x := by
  have sg (b : Bool) : (sign b : ℂ) = (sgn b : ℂ) := by cases b <;> simp [sign,sgn]
  fin_cases l <;> simp (config := { decide := true }) [coeff,Fin.prod_univ_six,sample,ZZ,XYZ,phase,action,entry,
    iphase,signAt,sg]
  ring

def expected (l : Fin 4) (a b : Bool) : ℤ :=
  if a then
    if b then ![120,8,-112,0] l else ![0,0,-8,-8] l
  else
    if b then ![0,0,-8,8] l else ![8,-8,0,0] l

set_option maxHeartbeats 2000000 in
theorem integer_table : ∀ (l : Fin 4) (a b : Bool),
    (∑ n : Fin 64, raw a (bits n) * raw b (flipWord (sample l) (bits n)) * signAt l (bits n)) =
    expected l a b := by decide +kernel

theorem observed (l : Fin 4) (a b : Bool) :
    pull V (matrix (sample l)) a b =
      adjust a * adjust b * iphase l * (expected l a b : ℂ) := by
  rw [pull,form_pauli,← Equiv.sum_comp enumerator,← integer_table,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro n _
  change conj (V a (bits n)) * V b (flipWord (sample l) (bits n)) * coeff (sample l) (bits n) = _
  rw [coeff_sample]
  simp only [V,map_mul,adjust_real,map_intCast,Int.cast_mul]
  ring

theorem ortho : Ortho V 8 := by
  refine ⟨by norm_num,?_⟩
  funext a b
  have e : eye (H := State) = matrix (sample 0) := matrix_one.symm
  rw [e,observed]
  cases a <;> cases b <;> simp (config := { decide := true }) [scaled,eye,adjust,iphase,expected,root_sq]
  norm_num

assert_kernel_only integer_table
assert_kernel_only observed
assert_kernel_only ortho
end Ring
end
end TetraStereo.Clar.Quantum
