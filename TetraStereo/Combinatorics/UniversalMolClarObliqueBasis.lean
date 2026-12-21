module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueRows

@[expose] public section

/-! # The fixed axes form a product of real orthonormal bases -/
namespace TetraStereo.Clar.Oblique
open Finset Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop}

def gate (c : Chart E) (i : Sites I) (b y : Bool) :=
  basis c (fun _ => b) i y

theorem local_basis (c : Chart E) (z : Bits I) (i) : basis c z i = gate c i (z i) := by
  cases i <;> rfl

theorem spin_orthogonal (t x y : Bool) :
    ∑ b, spin t x b * spin t y b = if x = y then (length t : ℂ) else 0 := by
  cases t <;> cases x <;> cases y <;> norm_num [Fintype.sum_bool,spin,slope,length]

theorem normalized (t : Bool) :
    (((Real.sqrt (length t))⁻¹ : ℝ) : ℂ)^2 * (length t : ℂ) = 1 := by
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,inv_pow,Real.sq_sqrt (length_pos t).le,
    inv_mul_cancel₀ (length_pos t).ne',Complex.ofReal_one]

theorem orthogonal (c : Chart E) (i : Sites I) (x y : Bool) :
    ∑ b, conj (gate c i x b) * gate c i y b = if x = y then 1 else 0 := by
  have re (b) : conj (gate c i x b) = gate c i x b := real_basis c (fun _ => x) _ _
  simp only [re]
  cases i with
  | inr j =>
    cases x <;> cases y <;> simp [gate,basis,multiply,vector,factorAt]
  | inl j =>
    let t := Stripe.tag c j
    let a := (((Real.sqrt (length t))⁻¹ : ℝ) : ℂ)
    change (∑ b, a * spin t x b * (a * spin t y b)) = _
    have r (b) : a * spin t x b * (a * spin t y b) = a^2 * (spin t x b * spin t y b) := by ring
    simp only [r,←mul_sum,spin_orthogonal]
    split
    · exact normalized t
    rw [mul_zero]

theorem global_basis [Fintype I] (c : Chart E) (x y : Bits I) :
    ∑ s : Bits I, conj (∏ i, basis c x i (s i)) * (∏ i, basis c y i (s i)) =
      if x = y then 1 else 0 := by
  simp only [map_prod,←prod_mul_distrib,local_basis]
  rw [← Fintype.prod_sum (fun i b => conj (gate c i (x i) b) * gate c i (y i) b)]
  simp only [orthogonal,Fintype.prod_boole,funext_iff]

assert_kernel_only orthogonal
assert_kernel_only global_basis
end
end TetraStereo.Clar.Oblique
