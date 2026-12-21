module

public import TetraStereo.Combinatorics.UniversalMolClarDichotomy
public import TetraStereo.Combinatorics.UniversalMolClarColumns

@[expose] public section

/-! # The finite-or-circle theorem in the matching span

The synthesis map sends a coefficient vector to the entire array
of stored spin amplitudes. Its range is exactly the corner image
of the polynomial bond space. The stripes identify the dimension
in a honeycomb chart without an assumption on the number of faces.
-/
namespace TetraStereo.Clar.Matching
open Finset Equiv MvPolynomial _root_.TetraStereo.Clar.Frame Module
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

abbrev Drawing (E : I → I → Prop) := {P : Perm I // Allowed E P}
abbrev Coeff (E : I → I → Prop) := Drawing E → ℂ
def signal (E : I → I → Prop) : Coeff E →ₗ[ℂ] (Bits I → ℂ) where
  toFun a z := ∑ P : Drawing E, if fits P.val z then a P else 0
  map_add' a b := by
    funext z
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp
  map_smul' c a := by
    funext z
    simp [mul_sum,mul_ite]

def space (E : I → I → Prop) := LinearMap.range (signal E)
def wave (a : Coeff E) := ∑ P, C (a P) * dimer P.val
def outcomes (p : Poly (Sites I)) := fun z => eval (pt z) p

theorem signal_apply (a : Coeff E) (z : Bits I) :
    signal E a z = ∑ P, if fits P.val z then a P else 0 := rfl

theorem total_reading (a : Coeff E) :
    signal E a (fun _ => false) = ∑ P, a P := by simp [signal_apply,fits]

theorem wave_in (a : Coeff E) : BondSpace E (wave a) :=
  Hull.sum _ _ fun P _ => .scale _ (.atom ⟨P.val,P.property,rfl⟩)

theorem wave_eval (a : Coeff E) : outcomes (wave a) = signal E a := by
  funext z
  simp [outcomes,wave,eval_dimer,signal_apply]

theorem outcomes_iff (p : Poly (Sites I)) (t : Thin p) :
    outcomes p ∈ space E ↔ BondSpace E p := by
  constructor
  · rintro ⟨a,h⟩
    have e : wave a = p := corners_ext (Columns.thin (wave_in _)) t
      (fun z => congrFun ((wave_eval _).trans h) z)
    rw [← e]
    exact wave_in _
  · intro hp
    clear t
    unfold BondSpace at hp
    induction hp with
    | zero =>
      rw [show outcomes (0 : Poly (Sites I)) = 0 by funext z;simp [outcomes]]
      exact (space E).zero_mem
    | atom h =>
      obtain ⟨P,e,rfl⟩ := h
      let Q : Drawing E := ⟨P,e⟩
      refine ⟨Pi.single Q 1,?_⟩
      funext z
      rw [signal_apply,sum_eq_single_of_mem Q (mem_univ _)]
      · simp [outcomes,eval_dimer,Q]
      · intro i _ hi;simp [hi]
    | @add u v _ _ g h =>
      have a := (space E).add_mem g h
      rw [show outcomes (u+v) = outcomes u + outcomes v by funext z;simp [outcomes]]
      exact a
    | @scale u c _ g =>
      have a := (space E).smul_mem c g
      rw [show outcomes (C c * u) = c • outcomes u by funext z;simp [outcomes]]
      exact a

theorem reading (p : Poly (Sites I)) (z : Bits I) :
    probability (outcomes p) z = prob p [] (pt z) := by
  have e : (univ.filter fun i => pt z i = 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have z0 := (Finset.mem_filter.mp hi).2
    unfold pt at z0
    split at z0 <;> simp at z0
  simp [probability,energy,outcomes,prob,total,e,minus]

theorem stable (E : I → I → Prop) : RealSpace (space E) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨fun P => conj (a P),?_⟩
  funext z
  simp only [signal_apply,map_sum]
  apply sum_congr rfl
  intro P _
  split <;> simp

theorem isolated (c : Chart E) (P : Drawing E) :
    ∃ z, ∀ Q : Drawing E, fits Q.val z ↔ Q = P := by
  by_cases e : Nonempty I
  · obtain ⟨i⟩ := e
    obtain ⟨z,_,_,uniq,_⟩ := stripes c P.property i
    refine ⟨make P.val z,fun Q => ⟨fun h => Subtype.ext (uniq _ Q.property h),?_⟩⟩
    rintro rfl
    exact fun _ => rfl
  · have emp : ∀ x : I, False := fun x => e ⟨x⟩
    exact ⟨fun _ => false,fun Q => ⟨fun _ => Subtype.ext (Equiv.ext fun x =>
      (emp x).elim),fun _ _ => rfl⟩⟩

theorem isolate_value (c : Chart E) (P : Drawing E) :
    ∃ z, ∀ a : Coeff E, signal E a z = a P := by
  obtain ⟨z,hz⟩ := isolated c P
  exact ⟨z,fun a => by simp [signal_apply,hz]⟩

theorem signal_inj (c : Chart E) : Function.Injective (signal E) := by
  intro a b e
  funext P
  obtain ⟨z,hz⟩ := isolate_value c P
  rw [← hz a,← hz b,e]

theorem dimension (c : Chart E) : finrank ℂ (space E) = Fintype.card (Drawing E) := by
  rw [space,LinearMap.finrank_range_of_inj (signal_inj c)]
  exact finrank_pi _

theorem finite_or_circle (E : I → I → Prop) :
    ((∀ j p, (fiber (space E) j p).Finite) ↔ IdentifiesReal (space E)) ∧
    (IdentifiesReal (space E) ∨ HasCircle (space E)) := dichotomy (stable E)

theorem uniform (c : Chart E) (ok : IdentifiesReal (space E)) (z : Bits I) (p : Bits I → ℝ) :
    ∃ T : Finset (space E), (T : Set (space E)) = fiber (space E) z p ∧
      T.card ≤ bound (Fintype.card (Drawing E)) := by
  rw [← dimension c]
  exact bounded ((real_iff (stable E)).mp ok) z p

assert_kernel_only outcomes_iff
assert_kernel_only reading
assert_kernel_only dimension
assert_kernel_only finite_or_circle
assert_kernel_only uniform
end
end TetraStereo.Clar.Matching
