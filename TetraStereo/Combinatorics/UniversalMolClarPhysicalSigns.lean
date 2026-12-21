module

public import TetraStereo.Combinatorics.UniversalMolClarPhysicalAxis

@[expose] public section

/-! # The exact laboratory labels of a stored event

The stored X label is reversed on the left. The stored computational
bit is reversed on the right. The remaining phase is a row sign on
the left that disappears in the physical effect.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*}

def swapLabel (i : Sites I) (axis bit : Bool) :=
  if Support.leftSide i = axis then !bit else bit

theorem swap_twice (i : Sites I) (a b : Bool) : swapLabel i a (swapLabel i a b) = b := by
  unfold swapLabel
  split <;> simp

def axes (w : Stripe.Event I) : Bits I := fun i => decide (w.y i = 0)

def label (w : Stripe.Event I) : Bits I :=
  fun i => if axes w i then decide (i ∈ w.neg) else decide (w.y i = 1)

def outcome (w : Stripe.Event I) : Bits I :=
  fun i => swapLabel i (axes w i) (label w i)

def rowSign (w : Stripe.Event I) (i : Sites I) : ℂ :=
  if Support.leftSide i && label w i then -1 else 1

theorem lab_row (w : Stripe.Event I) (i : Sites I) (b : Bool) :
    lab (rows w) i b = rowSign w i * setting (axes w) (outcome w) i b := by
  by_cases m : i ∈ w.neg
  · have h := w.valid i m
    cases i <;> cases b <;>
      norm_num [lab,rows,multiply,half,factor,rowSign,setting,axes,outcome,swapLabel,
        Support.leftSide,label,bra,m,h] <;> ring
  have h := w.grid i
  simp only [grid,mem_insert,mem_singleton] at h
  rcases h with h|h|h
  all_goals
    cases i <;> cases b <;>
      norm_num [lab,rows,multiply,half,slot,factor,rowSign,setting,axes,outcome,swapLabel,
        Support.leftSide,label,bra,m,h] <;> ring

theorem lab_projector (w : Stripe.Event I) (i : Sites I) :
    projector (lab (rows w) i) = projector (setting (axes w) (outcome w) i) := by
  funext x y
  rw [projector,lab_row,lab_row,projector,rowSign]
  split <;> simp

variable [Fintype I] {r : ℕ} {A : Ens (Bits I) r}

theorem signed_effect (w : Stripe.Event I) :
    effect (lab (rows w)) = effect (setting (axes w) (outcome w)) := by
  rw [effect_tens,effect_tens]
  exact congrArg tens (funext (lab_projector w))

theorem event_read {g : Fin r → Poly (Sites I)} (w : Stripe.Event I) (t : ∀ j, Thin (g j))
    (e : ∀ j, Support.convert (ket A j) = Matching.outcomes (g j)) :
    read A (effect (setting (axes w) (outcome w))) = (w.probability (Stripe.raw g) : ℂ) := by
  rw [←signed_effect,measured w t e]

assert_kernel_only lab_row
assert_kernel_only signed_effect
assert_kernel_only event_read
end
end TetraStereo.Clar.Physical
