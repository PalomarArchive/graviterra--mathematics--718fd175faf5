module

public import TetraStereo.Combinatorics.UniversalMolClarContractBorn
public import TetraStereo.Combinatorics.UniversalMolClarObliqueDouble

@[expose] public section

/-! # Three fixed axes in stored coordinates -/
namespace TetraStereo.Clar.Oblique
open Finset Equiv Columns MvPolynomial Product
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def vector (c : Chart E) (z : Bits I) : Row (Sites I) :=
  Sum.elim (fun j => spin (Stripe.tag c j) (z (.inl j)))
    (fun i b => if b = z (.inr i) then 1 else 0)

def length (t : Bool) : ℝ := if t then 2 else 5

def factorAt (c : Chart E) : Sites I → ℂ :=
  Sum.elim (fun j => ((Real.sqrt (length (Stripe.tag c j)))⁻¹ : ℝ)) (fun _ => 1)

def basis (c : Chart E) (z : Bits I) := multiply (factorAt c) (vector c z)

theorem length_pos (t : Bool) : 0 < length t := by cases t <;> norm_num [length]

theorem factor_ne (c : Chart E) (i : Sites I) : factorAt c i ≠ 0 := by
  cases i with
  | inl j =>
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (length_pos _)).ne')
  | inr j => exact one_ne_zero

theorem real_basis (c : Chart E) (z : Bits I) : IsReal (basis c z) := by
  intro i b
  cases i <;> simp [basis,multiply,vector,factorAt,spin,slope]
  split_ifs <;> simp [map_ofNat]

variable [Fintype I]

theorem restrict (c : Chart E) (z : Bits I) (P : Perm I) :
    dot (vector c z) (fun s => eval (pt s) (dimer P)) = pattern (weights c z) P := by
  let w : Bits I := Sum.elim (fun j => z (.inr (P.symm j))) (fun i => z (.inr i))
  have fitsw : fits P w := by intro i;simp [w]
  rw [dot,sum_eq_single_of_mem w (mem_univ _)]
  · rw [eval_dimer,ite_eq_left fitsw,mul_one,Fintype.prod_sum_type]
    have r : (∏ i, vector c z (.inr i) (w (.inr i))) = 1 := by simp [vector,w]
    rw [r,mul_one,← Equiv.prod_comp P (fun j => vector c z (.inl j) (w (.inl j)))]
    simp [pattern,weights,vector,w]
  intro s _ ne
  by_cases f : fits P s
  · have diff : ∃ i, s (.inr i) ≠ z (.inr i) := by
      by_contra! h
      apply ne
      funext l
      cases l with
      | inl j =>
        have u := (f (P.symm j)).trans (h _)
        simpa [w] using u
      | inr i => exact h i
    obtain ⟨i,hi⟩ := diff
    rw [prod_eq_zero (mem_univ (.inr i)) (by simp [vector,hi]),zero_mul]
  rw [eval_dimer,ite_eq_right f,mul_zero]

theorem intensity_term (c : Chart E) (z : Bits I) (d : Double E) :
    Product.intensity (basis c z) (column d) =
      (∏ i, factorAt c i)^2 * term (weights c z) (count d) := by
  rw [column,cross _ (thin_dimer _) (thin_dimer _),basis,scaled,scaled,restrict,restrict,terms]
  ring

theorem intensity_full (c : Chart E) (A : Double E → ℂ)
    (h : ∀ z, ∑ d, A d * Product.intensity (basis c z) (column d) = 0) :
    ∀ d, A d = 0 := by
  apply full c
  intro z
  have t : (∏ i, factorAt c i)^2 ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => factor_ne c i)
  apply mul_left_cancel₀ t
  rw [mul_zero,←h z,mul_sum]
  exact sum_congr rfl fun d _ => by rw [intensity_term,mul_left_comm]

assert_kernel_only real_basis
assert_kernel_only restrict
assert_kernel_only intensity_full
end
end TetraStereo.Clar.Oblique
