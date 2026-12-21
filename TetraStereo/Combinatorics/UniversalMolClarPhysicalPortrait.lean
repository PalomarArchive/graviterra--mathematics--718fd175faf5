module

public import TetraStereo.Combinatorics.UniversalMolClarPhysicalMarginal

@[expose] public section

/-! # The intensity polynomial of an arbitrary physical ensemble

Taking corners and the signed bit conversion gives a two-sided
inverse to the chart on thin polynomials. This correspondence
preserves trace and identifies the matching span columnwise.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] {r : ℕ} {A : Ens (Bits I) r} {f : Fin r → Poly (Sites I)}

theorem mass_raw (e : ∀ j, Support.convert (ket A j) = Matching.outcomes (f j)) :
    read A eye = (∑ j, total (f j) : ℝ) := by
  rw [read_energy,Complex.ofReal_inj]
  unfold energy
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change Frame.energy (ket A j) = Frame.energy (Matching.outcomes (f j))
  rw [←e,Support.convert_energy]

def prepare (f : Fin r → Poly (Sites I)) : Ens (Bits I) r :=
  fun x j => Support.convert (Matching.outcomes (f j)) x

theorem invert (f : Fin r → Poly (Sites I)) (j) :
    Support.convert (ket (prepare f) j) = Matching.outcomes (f j) :=
  Support.convert_twice _

variable [DecidableEq I] {E : I → I → Prop}

def polynomial (A : Ens (Bits I) r) (j : Fin r) := Quantum.chart (Support.convert (ket A j))
def portrait (A : Ens (Bits I) r) := Stripe.raw (polynomial A)

theorem thin (A : Ens (Bits I) r) (j) : Thin (polynomial A j) := chart_thin _

theorem corners (A : Ens (Bits I) r) (j) :
    Support.convert (ket A j) = Matching.outcomes (polynomial A j) :=
  (funext (chart_corner _)).symm

theorem prepare_polynomial (A : Ens (Bits I) r) : prepare (polynomial A) = A := by
  funext x j
  rw [prepare,←corners,Support.convert_twice]
  rfl

theorem polynomial_prepare (t : ∀ j, Thin (f j)) : polynomial (prepare f) = f := by
  funext j
  rw [polynomial,invert]
  exact chart_onto (t j)

theorem drawn : Support.Drawn E A ↔ ∀ j, BondSpace E (polynomial A j) := by
  rw [Support.drawn_iff]
  refine forall_congr' fun j => ?_
  rw [Support.stored_iff,corners,Matching.outcomes_iff _ (thin A j)]

theorem mass (A : Ens (Bits I) r) :
    read A eye = (∑ j, total (polynomial A j) : ℝ) :=
  Eq.trans (read_inst A _) (mass_raw (corners A))

theorem event (A : Ens (Bits I) r) (w : Stripe.Event I) :
    read A (effect (setting (axes w) (outcome w))) = (w.probability (portrait A) : ℂ) :=
  event_lab w (thin A) (corners A)

theorem joint (A : Ens (Bits I) r) (a z : Bits I) :
    read A (effect (setting a z)) = ((storedEvent a z).probability (portrait A) : ℂ) :=
  setting_lab a z (thin A) (corners A)

theorem partial_read (A : Ens (Bits I) r) (S : Finset (Sites I)) (a z : Bits I) :
    read A (marginal S a z) = (partialLaw S a z (portrait A) : ℂ) :=
  marginal_read S a z (thin A) (corners A)

assert_kernel_only prepare_polynomial
assert_kernel_only polynomial_prepare
assert_kernel_only drawn
assert_kernel_only mass
assert_kernel_only event
assert_kernel_only joint
assert_kernel_only partial_read
end
end TetraStereo.Clar.Physical
