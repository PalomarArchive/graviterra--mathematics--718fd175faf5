module

public import TetraStereo.Combinatorics.UniversalMolClarPhysicalSigns

@[expose] public section

/-! # Every labelled laboratory setting is a stored event

The order chosen for the negative sites is immaterial. The inverse
is on settings and outcome labels, so it does not require quotienting
the event data type by permutations of its list.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I]

def storedEvent (a z : Bits I) : Stripe.Event I where
  y i := if a i then 0 else if swapLabel i false (z i) then 1 else -1
  grid i := by split_ifs <;> simp [grid]
  neg := (univ.filter fun i => a i = true ∧ swapLabel i true (z i) = true).toList
  nd := nodup_toList _
  valid i h := ite_eq_left (mem_filter.mp (mem_toList.mp h)).2.1

theorem axes_stored (a z : Bits I) : axes (storedEvent a z) = a := by
  funext i
  cases h : a i <;> cases k : swapLabel i false (z i) <;> norm_num [axes,storedEvent,h,k]

theorem outcome_stored (a z : Bits I) : outcome (storedEvent a z) = z := by
  funext i
  rw [outcome,label,axes_stored]
  cases h : a i <;> cases k : swapLabel i false (z i) <;>
    norm_num [storedEvent,h,k,swap_twice] <;>
    exact (congrArg (swapLabel i false) k.symm).trans (swap_twice i _ _)

def flips (a : Bits I) : ℕ := (univ.filter fun i => a i = true).card

theorem axes_cost (w : Stripe.Event I) :
    flips (axes w) = (univ.filter fun i => w.y i = 0).card := by
  simp [flips,axes]

theorem stored_cost (a z : Bits I) :
    (univ.filter fun i => (storedEvent a z).y i = 0).card = flips a := by
  rw [←axes_cost,axes_stored]

variable {r : ℕ} {A : Ens (Bits I) r}

theorem setting_read {g : Fin r → Poly (Sites I)} (a z : Bits I) (t : ∀ j, Thin (g j))
    (e : ∀ j, Support.convert (ket A j) = Matching.outcomes (g j)) :
    read A (effect (setting a z)) = ((storedEvent a z).probability (Stripe.raw g) : ℂ) := by
  rw [←event_read _ t e,axes_stored,outcome_stored]

assert_kernel_only axes_stored
assert_kernel_only outcome_stored
assert_kernel_only stored_cost
assert_kernel_only setting_read
end
end TetraStereo.Clar.Physical
