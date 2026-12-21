module

public import TetraStereo.Combinatorics.UniversalMolClarTwinWords
public import TetraStereo.Combinatorics.UniversalMolClarPhysicalInverse

@[expose] public section

/-! # The same readout as actual labelled X/Z events -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

/-- True requests X, false requests Z. Only odd left rows use X. -/
def mask (c : Chart E) : Bits I := Sum.elim (fun j => !Stripe.tag c j) (fun _ => false)

def labels (c : Chart E) (z : Bits I) : Bits I :=
  fun i => Physical.swapLabel i (mask c i) (z i)

theorem involutive (c : Chart E) (z : Bits I) : labels c (labels c z) = z :=
  funext fun i => Physical.swap_twice i (mask c i) (z i)

def relabel (c : Chart E) : Equiv.Perm (Bits I) :=
  ⟨labels c,labels c,involutive c,involutive c⟩

theorem projector (c : Chart E) (z : Bits I) (i : Sites I) :
    Physical.projector (physical 1 c z i) =
      Physical.projector (Physical.setting (mask c) (labels c z) i) := by
  have half : unit 1 = Dimer.d := by norm_num [unit,Dimer.d,Complex.ofReal_inv]
  funext p q
  cases i with
  | inr i =>
    rw [Physical.projector,lab_right,lab_right]
    simp [Physical.projector,Physical.setting,Physical.bra,mask,labels,
      Physical.swapLabel,Support.leftSide,delta]
  | inl j =>
    cases h : Stripe.tag c j with
    | true =>
      rw [Physical.projector,lab_computational _ _ _ h,lab_computational _ _ _ h]
      cases r : z (.inl j) <;> cases p <;> cases q <;>
        simp [Physical.projector,Physical.setting,Physical.bra,mask,labels,
          Physical.swapLabel,Support.leftSide,delta,h,r]
    | false =>
      rw [Physical.projector,lab_tilted _ _ _ h,lab_tilted _ _ _ h,half]
      cases r : z (.inl j) <;> cases p <;> cases q <;>
        simp [Physical.projector,Physical.setting,Physical.bra,mask,labels,
          Physical.swapLabel,Support.leftSide,h,r]

variable [Fintype I] {f : Poly (Sites I)}

theorem effect_eq (c : Chart E) (z : Bits I) :
    effect (physical 1 c z) = effect (Physical.setting (mask c) (labels c z)) := by
  rw [Physical.effect_tens,Physical.effect_tens]
  exact congrArg tens (funext (projector c z))

def event (c : Chart E) (z : Bits I) := Physical.storedEvent (mask c) (labels c z)

theorem fixed (c : Chart E) (z : Bits I) :
    Physical.axes (event c z) = mask c ∧ Physical.outcome (event c z) = labels c z :=
  ⟨Physical.axes_stored _ _,Physical.outcome_stored _ _⟩

theorem event_eq (c : Chart E) (z : Bits I) (hf : Stripe.PhysicalData E f) :
    (event c z).probability f = Product.probability (basis 1 c z) f := by
  obtain ⟨J,inst,F,h,_,rfl⟩ := hf
  have thin := fun j => Columns.thin (h j)
  let w := event c z
  have eq : effect (lab (Physical.rows w)) = effect (lab (basis 1 c z)) := by
    rw [Physical.signed_effect,show Physical.axes w = _ from (fixed c z).1,
      show Physical.outcome w = _ from (fixed c z).2]
    exact (effect_eq c z).symm
  rw [←Physical.event_eq w thin,Product.born (Physical.rows_real _) thin,
    Product.born (real_basis _ _ _) thin]
  apply sum_congr rfl
  intro j _
  let v := Support.convert (Matching.outcomes (F j))
  have e := congrArg (Quantum.form v v) eq
  rw [form_effect,form_effect,lab_dot,lab_dot] at e
  unfold v at e
  rw [Support.convert_twice] at e
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self]
  exact e

theorem pauli_minimum (c : Chart E) :
    ∃ U : Finset (Bits I), U.card = Fintype.card (Double E) - 1 ∧
      Stripe.Complete E (fun z : ↥U => (event c z.val).probability) := by
  obtain ⟨U,len,ok⟩ := selected (t := 1) one_ne_zero c
  refine ⟨U,len,fun f h hf hh eq => ok.complete f h hf hh ?_⟩
  intro z
  rw [←event_eq c _ hf,←event_eq c _ hh]
  exact eq z

assert_kernel_only effect_eq
assert_kernel_only fixed
assert_kernel_only event_eq
assert_kernel_only pauli_minimum
end
end TetraStereo.Clar.Twin
