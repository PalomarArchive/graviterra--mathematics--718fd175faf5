module

public import TetraStereo.Combinatorics.UniversalMolClarPhysicalHalf

@[expose] public section

/-! # Normalizing each stored event

At a zero grid coordinate the two half-amplitudes are multiplied
by sqrt 2. At all other sites the lab spinors are already unit
vectors. The identity uses arbitrary thin ensemble amplitudes.
-/
namespace TetraStereo.Clar.Physical
open Finset MvPolynomial Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I J : Type*}

def factor (w : Stripe.Event I) (i : Sites I) : ℂ := if w.y i = 0 then 2*Dimer.d else 1

def rows (w : Stripe.Event I) : Row (Sites I) := multiply (factor w) (half w.neg w.y)

theorem rows_real (w : Stripe.Event I) : IsReal (rows w) := by
  intro i b
  have h : conj (factor w i) = factor w i := by simp [factor,apply_ite conj,map_ofNat]
  simp only [rows,multiply,map_mul,h]
  unfold half
  split <;> cases b <;> simp [slot,realGrid w.grid,map_ofNat]

theorem factor_norm (w : Stripe.Event I) (i : Sites I) :
    Complex.normSq (factor w i) = if w.y i = 0 then 2 else 1 := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,factor]
  split
  · simp [map_ofNat]
    linear_combination 4 * Dimer.d_sq
  · simp

variable [Fintype I] [Fintype J] {f : J → Poly (Sites I)}

theorem event_eq (w : Stripe.Event I) (t : ∀ j, Thin (f j)) :
    Product.probability (rows w) (Stripe.raw f) = w.probability (Stripe.raw f) := by
  rw [born (rows_real w) t,Stripe.Event.ensemble w t]
  have e : Complex.normSq (∏ i, factor w i) =
      2 ^ (univ.filter fun i => w.y i = 0).card := by
    simp only [map_prod,factor_norm,←prod_filter,prod_const]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change Complex.normSq (dot (multiply (factor w) _) (Matching.outcomes (f j))) = _
  rw [Product.scaled,map_mul,e,half_dot (t j)]

variable {r : ℕ} {A : Ens (Bits I) r}

theorem measured {g : Fin r → Poly (Sites I)} (w : Stripe.Event I) (t : ∀ j, Thin (g j))
    (e : ∀ j, Support.convert (ket A j) = Matching.outcomes (g j)) :
    read A (effect (lab (rows w))) = (w.probability (Stripe.raw g) : ℂ) := by
  rw [lab_born (rows_real w) t e,event_eq w t]

assert_kernel_only event_eq
assert_kernel_only measured
end
end TetraStereo.Clar.Physical
