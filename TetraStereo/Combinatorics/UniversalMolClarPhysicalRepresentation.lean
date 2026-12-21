module

public import TetraStereo.Combinatorics.UniversalMolClarPhysicalPortrait

@[expose] public section

/-! # Exact range and equality of the physical measurement map -/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section
universe u
variable {I : Type u} [Fintype I] {E : I → I → Prop}

omit [Fintype I] in
theorem rename {J K : Type*} [Fintype J] [Fintype K] (e : K ≃ J) (f : J → Poly (Sites I)) :
    Stripe.raw (f ∘ e) = Stripe.raw f := by
  simp only [Stripe.raw,Columns.intensity,map_one,one_mul,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => normSq (f j))

variable [DecidableEq I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem represented (d : Support.Drawn E A) (m : read A eye = 1) :
    Stripe.PhysicalData E (portrait A) := by
  let K := ULift.{u} (Fin r)
  let e : K ≃ Fin r := Equiv.ulift
  rw [mass,Complex.ofReal_eq_one] at m
  exact ⟨K,inferInstance,polynomial A ∘ e,fun j => drawn.mp d (e j),
    (Equiv.sum_comp e (fun j => total (polynomial A j))).trans m,
    (rename e (polynomial A)).symm⟩

theorem realizes {p : Poly (Sites I)} (d : Stripe.PhysicalData E p) :
    ∃ (r : ℕ) (A : Ens (Bits I) r), Support.Drawn E A ∧ read A eye = 1 ∧ portrait A = p := by
  obtain ⟨J,_,f,h,m,rfl⟩ := d
  let e := (Fintype.equivFin J).symm
  let A := prepare (f ∘ e)
  have a : polynomial A = f ∘ e := polynomial_prepare fun j => Columns.thin (h (e j))
  refine ⟨_,A,drawn.mpr ?_,?_,?_⟩
  · rw [a]
    exact fun j => h (e j)
  · rw [mass,Complex.ofReal_eq_one,a]
    exact (Equiv.sum_comp e (fun j => total (f j))).trans m
  · rw [portrait,a,rename]

theorem range_iff (p : Poly (Sites I)) : Stripe.PhysicalData E p ↔
    ∃ (r : ℕ) (A : Ens (Bits I) r), Support.Drawn E A ∧ read A eye = 1 ∧ portrait A = p :=
  ⟨realizes,by rintro ⟨_,_,h,m,rfl⟩; exact represented h m⟩

def Tables (A : Ens (Bits I) r) (B : Ens (Bits I) s) :=
  ∀ a z, read A (effect (setting a z)) = read B (effect (setting a z))

def MarginalTables (A : Ens (Bits I) r) (B : Ens (Bits I) s) :=
  ∀ S a z, read A (marginal S a z) = read B (marginal S a z)

theorem all_events : Tables A B ↔
    ∀ w : Stripe.Event I, w.probability (portrait A) = w.probability (portrait B) := by
  constructor
  · intro h w
    exact Complex.ofReal_injective ((event A w).symm.trans
      ((h _ _).trans (event B w)))
  · intro h a z
    rw [joint,joint,h]

theorem all_marginals : MarginalTables A B ↔ Tables A B := by
  constructor
  · intro h a z
    have k := h univ a z
    simpa only [marginal,mem_univ,ite_true,setting,effect_tens] using k
  intro h S a z
  rw [marginal_sum,marginal_sum]
  exact sum_congr rfl fun _ _ => h _ _

theorem tables_iff (c : Chart E) (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) :
    Tables A B ↔ portrait A = portrait B :=
  all_events.trans (Stripe.statistics c (represented ha ma) (represented hb mb))

assert_kernel_only range_iff
assert_kernel_only all_events
assert_kernel_only all_marginals
assert_kernel_only tables_iff
end
end TetraStereo.Clar.Physical
