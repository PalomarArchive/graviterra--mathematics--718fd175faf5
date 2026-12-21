module

public import TetraStereo.Combinatorics.UniversalMolClarPhysicalInverse

@[expose] public section

/-! # Marginal outcomes of normalized laboratory settings

The physical effect of a recorded subevent has identities at
all unrecorded spins. Its polynomial functional is the sum over
all full labels extending the recorded ones, each counted once.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I H K : Type*} {r : ℕ}


theorem read_inst {f g : Fintype H} (A : Ens H r) (M : Obs H) :
    @Quantum.read H r f A M = @Quantum.read H r g A M := by
  rw [Subsingleton.elim f g]

theorem read_many [Fintype H] (A : Ens H r) (M : K → Obs H) (S : Finset K) :
    read A (∑ k ∈ S, M k) = ∑ k ∈ S, read A (M k) := by
  induction S using Finset.induction_on with
  | empty => simp [Quantum.read,pair]
  | @insert k S h ih =>
    rw [sum_insert h,sum_insert h,←ih]
    exact pair_add _ _ _

variable [Fintype I] [DecidableEq I]

def extensions (S : Finset (Sites I)) (z : Bits I) : Finset (Bits I) :=
  univ.filter fun y => ∀ i ∈ S, y i = z i

def marginal (S : Finset (Sites I)) (a z : Bits I) : Obs (Bits I) :=
  tens (fun i => if i ∈ S then projector (bra (a i) (z i)) else eye)

def partialLaw (S : Finset (Sites I)) (a z : Bits I) : Poly (Sites I) →ₗ[ℝ] ℝ :=
  ∑ y ∈ extensions S z, (storedEvent a y).probability

theorem sum_extensions (S : Finset (Sites I)) (a z : Bits I) :
    marginal S a z = ∑ y ∈ extensions S z, effect (setting a y) := by
  funext x t
  let f (i : Sites I) (b : Bool) : ℂ :=
    if i ∈ S → b = z i then projector (bra (a i) b) (x i) (t i) else 0
  have localEq (i : Sites I) :
      (if i ∈ S then projector (bra (a i) (z i)) else eye) (x i) (t i) = ∑ b, f i b := by
    by_cases p : i ∈ S
    · simp [f,p]
    · rw [ite_eq_right p,←complete (a i)]
      simp [f,p]
  simp only [marginal,tens,localEq,Fintype.prod_sum,extensions,Finset.sum_apply,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split
  next e =>
    rw [effect_tens]
    exact prod_congr rfl fun i _ => ite_eq_left (e i)
  next e =>
    push Not at e
    obtain ⟨i,m,k⟩ := e
    exact prod_eq_zero (mem_univ i) (ite_eq_right (fun h => k (h m)))

theorem sum_settings (a : Bits I) : (∑ y, effect (setting a y)) = eye := by
  simpa [marginal,extensions,tens_eye] using
    (sum_extensions ∅ a (fun _ => false)).symm

theorem marginal_sum (A : Ens (Bits I) r) (S : Finset (Sites I)) (a z : Bits I) :
    read A (marginal S a z) = ∑ y ∈ extensions S z, read A (effect (setting a y)) := by
  rw [sum_extensions,read_many]

variable {A : Ens (Bits I) r}

theorem setting_lab {g : Fin r → Poly (Sites I)} (a z : Bits I) (t : ∀ j, Thin (g j))
    (e : ∀ j, Support.convert (ket A j) = Matching.outcomes (g j)) :
    read A (effect (setting a z)) = ((storedEvent a z).probability (Stripe.raw g) : ℂ) :=
  Eq.trans (read_inst A _) (setting_read a z t e)

theorem event_lab {g : Fin r → Poly (Sites I)} (w : Stripe.Event I) (t : ∀ j, Thin (g j))
    (e : ∀ j, Support.convert (ket A j) = Matching.outcomes (g j)) :
    read A (effect (setting (axes w) (outcome w))) = (w.probability (Stripe.raw g) : ℂ) :=
  Eq.trans (read_inst A _) (event_read w t e)

theorem marginal_read {g : Fin r → Poly (Sites I)} (S : Finset (Sites I)) (a z : Bits I)
    (t : ∀ j, Thin (g j)) (e : ∀ j, Support.convert (ket A j) = Matching.outcomes (g j)) :
    read A (marginal S a z) = (partialLaw S a z (Stripe.raw g) : ℂ) := by
  rw [marginal_sum,partialLaw,LinearMap.sum_apply,Complex.ofReal_sum]
  exact sum_congr rfl fun y _ => setting_lab a y t e

assert_kernel_only sum_settings
assert_kernel_only sum_extensions
assert_kernel_only marginal_read
end
end TetraStereo.Clar.Physical
