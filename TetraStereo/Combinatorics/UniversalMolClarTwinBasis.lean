module

public import TetraStereo.Combinatorics.UniversalMolClarTwinIndependent
public import TetraStereo.Combinatorics.UniversalMolClarProductBond

@[expose] public section

/-! # A two-axis product basis with arbitrary real slope -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

def tilted (t : ℝ) (s b : Bool) : ℂ :=
  if s then (if b then -1 else t) else (if b then t else 1)

def nontrivial (t : ℝ) (h : t ≠ 0) : Gate where
  W := tilted t
  nz s b := by cases s <;> cases b <;> simp [tilted,h]
  apart s b ne := by
    have p : (1 : ℝ) + t^2 ≠ 0 := by positivity
    have q : (1 : ℂ) + (t : ℂ)^2 ≠ 0 := by exact_mod_cast p
    have nz : (t : ℂ) ≠ 0 := by exact_mod_cast h
    intro eq
    apply q
    cases s <;> cases b <;> simp [tilted] at ne eq
    · field_simp at eq
      linear_combination eq
    field_simp at eq
    linear_combination -eq

def delta (s b : Bool) : ℂ := if b = s then 1 else 0

def vector (t : ℝ) (c : Chart E) (z : Bits I) : Row (Sites I) :=
  Sum.elim (fun j => if Stripe.tag c j then delta (z (.inl j)) else tilted t (z (.inl j)))
    (fun i => delta (z (.inr i)))

def unit (t : ℝ) : ℂ := ((Real.sqrt (1 + t^2))⁻¹ : ℝ)

def factor (t : ℝ) (c : Chart E) : Sites I → ℂ :=
  Sum.elim (fun j => if Stripe.tag c j then 1 else unit t) (fun _ => 1)

def basis (t : ℝ) (c : Chart E) (z : Bits I) := multiply (factor t c) (vector t c z)

theorem factor_ne (t : ℝ) (c : Chart E) (i : Sites I) : factor t c i ≠ 0 := by
  have k : unit t ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  cases i <;> simp [factor]
  split <;> simp [k]

theorem real_basis (t : ℝ) (c : Chart E) (z : Bits I) : IsReal (basis t c z) := by
  intro i b
  cases i with
  | inl j =>
    cases p : Stripe.tag c j <;> cases y : z (.inl j) <;> cases b <;>
      simp [basis,multiply,vector,factor,delta,unit,tilted,p,y]
  | inr i =>
    cases y : z (.inr i) <;> cases b <;> simp [basis,multiply,vector,factor,delta,y]

theorem length (t : ℝ) : unit t ^ 2 * (1 + (t:ℂ)^2) = 1 := by
  have h : 0 < (1:ℝ) + t^2 := by positivity
  have eq : (Real.sqrt (1 + t^2))⁻¹ ^ 2 * (1 + t^2) = 1 := by
    rw [inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  unfold unit
  exact_mod_cast eq

theorem orthogonal (t : ℝ) (c : Chart E) : Basis (basis t c) := by
  constructor
  · intro z i
    cases i <;> rfl
  intro i x y
  have re (b) := real_basis t c (fun _ => x) i b
  simp only [re]
  cases i with
  | inr i =>
    cases x <;> cases y <;> simp [basis,multiply,vector,factor,delta]
  | inl j =>
    cases p : Stripe.tag c j
    · have h := length t
      cases x <;> cases y <;>
        simp [basis,multiply,vector,factor,tilted,p] <;> first | ring1 | linear_combination h
    cases x <;> cases y <;> simp [basis,multiply,vector,factor,p,delta]

theorem lab_basis (t : ℝ) (c : Chart E) : Basis (fun z => lab (basis t c z)) :=
  (orthogonal t c).lab

assert_kernel_only nontrivial
assert_kernel_only orthogonal
assert_kernel_only lab_basis
end
end TetraStereo.Clar.Twin
