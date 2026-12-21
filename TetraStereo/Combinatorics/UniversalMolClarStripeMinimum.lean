module

public import TetraStereo.Combinatorics.UniversalMolClarStripeCone

@[expose] public section

/-! # Exact minimum number of entries for the mixed X/Z table

D is the number of distinct doubled drawings. D-1 labelled stripe
events suffice on unit-trace targets. Even arbitrary real linear
functionals on the intensity need at least D-1 scalar readings.
This counts reported entries rather than basis settings.
-/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
universe u
variable {I : Type u} [Fintype I] {E : I → I → Prop}
  {J K : Type u} [Fintype J] [Fintype K]
  {A : J → Poly (Sites I)} {B : K → Poly (Sites I)}

def Complete (E : I → I → Prop) {T : Type*} (L : T → Poly (Sites I) →ₗ[ℝ] ℝ) :=
  ∀ f g, PhysicalData E f → PhysicalData E g → (∀ t, L t f = L t g) → f = g

variable {T : Type*} {L : T → Poly (Sites I) →ₗ[ℝ] ℝ}

theorem Complete.unnormalized (ok : Complete E L) (ha : ∀ j, BondSpace E (A j))
    (hb : ∀ j, BondSpace E (B j)) (m : trace (raw A) = trace (raw B))
    (e : ∀ t, L t (raw A) = L t (raw B)) : raw A = raw B := by
  by_cases nz : trace (raw A) = 0
  · rw [empty ha nz,empty hb (m.symm.trans nz)]
  have n : trace (raw B) ≠ 0 := m ▸ nz
  have eq := ok _ _ (normalize ha nz) (normalize hb n)
    (fun t => by rw [map_smul,map_smul,e,m])
  rw [←m] at eq
  exact smul_right_injective _ (inv_ne_zero nz) eq

def augmented (E : I → I → Prop) (L : T → Poly (Sites I) →ₗ[ℝ] ℝ) :=
  (LinearMap.pi fun j : Option T => Option.elim j trace L).comp (model E)

theorem Complete.lower [Fintype T] (ok : Complete E L) (c : Chart E) :
    Fintype.card (Double E) - 1 ≤ Fintype.card T := by
  have inj : Function.Injective (augmented E L) := by
    intro a b eq
    have z : augmented E L (a-b) = 0 := by rw [map_sub,eq,sub_self]
    obtain ⟨P,Q,p,q,h⟩ := realize (a-b)
    have mt : trace (model E (a-b)) = 0 := congrFun z none
    rw [h,map_sub,sub_eq_zero] at mt
    have same (t : T) : L t (raw P) = L t (raw Q) := by
      have k : L t (model E (a-b)) = 0 := congrFun z (some t)
      rwa [h,map_sub,sub_eq_zero] at k
    apply sub_eq_zero.mp
    exact faithful c (h.trans (sub_eq_zero.mpr (ok.unnormalized p q mt same)))
  have card := LinearMap.finrank_le_finrank_of_injective (f := augmented E L) inj
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_option] at card
  omega

def FixedLeft (c : Chart E) (w : Event I) :=
  w.neg = [] ∧ ∀ j, w.y (.inl j) = spin (tag c j)

theorem select (c : Chart E) :
    ∃ S : Finset (Double E), S.card = Fintype.card (Double E) - 1 ∧
      Complete E (fun d : ↥S => (event c d.val).probability) := by
  by_cases n : Nonempty (Double E)
  · obtain ⟨t,_,h⟩ := (univ : Finset (Double E)).exists_max_image (size c)
      (univ_nonempty_iff.mpr n)
    refine ⟨univ.erase t,by rw [card_erase_of_mem (mem_univ _),card_univ],?_⟩
    intro f g hf hg same
    apply recover_except c (t := t) (fun d => h d (mem_univ _)) hf.generated hg.generated
      (hf.trace.trans hg.trace.symm)
    exact fun d ne => (positive_iff hf hg (event c d) rfl).mp
      (same ⟨d,mem_erase.mpr ⟨ne,mem_univ _⟩⟩)
  have : IsEmpty (Double E) := not_nonempty_iff.mp n
  refine ⟨∅,by simp,fun _ _ hf hg _ => recover c hf.generated hg.generated (fun d => ?_)⟩
  exact isEmptyElim d

theorem minimum (c : Chart E) :
    (∃ W : Finset (Event I), W.card = Fintype.card (Double E) - 1 ∧
      (∀ w ∈ W, FixedLeft c w) ∧ Complete E (fun w : ↥W => w.val.probability)) ∧
    (∀ W : Finset (Event I), Complete E (fun w : ↥W => w.val.probability) →
      Fintype.card (Double E) - 1 ≤ W.card) := by
  constructor
  · obtain ⟨S,n,k⟩ := select c
    have inj : Function.Injective (event c) := fun i j h => distinct c (congrArg Event.y h)
    refine ⟨S.image (event c),(card_image_of_injective _ inj).trans n,?_,?_⟩
    · intro w hw
      obtain ⟨d,_,rfl⟩ := mem_image.mp hw
      exact ⟨rfl,fun _ => rfl⟩
    · intro f g hf hg obs
      exact k _ _ hf hg fun d => obs ⟨_,mem_image_of_mem _ d.property⟩
  · intro W k
    simpa only [Fintype.card_coe] using k.lower c

assert_kernel_only Complete.lower
assert_kernel_only minimum
end
end TetraStereo.Clar.Stripe
