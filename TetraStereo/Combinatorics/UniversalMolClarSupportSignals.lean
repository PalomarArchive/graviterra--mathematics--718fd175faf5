module

public import TetraStereo.Combinatorics.UniversalMolClarSupportHoneycomb
public import TetraStereo.Combinatorics.UniversalMolClarSupportOrientation
public import TetraStereo.Combinatorics.UniversalMolClarLoopPairs

@[expose] public section

/-! # Equivalence of the physical spin span and stored matching signals

No full-rank condition on double drawings is used. The signed bit swap
is its own inverse and preserves labelled probabilities after the same
permutation of outcomes. The normalized bond vectors supply the common
factor of one over the square root of two for every matched pair.
-/
namespace TetraStereo.Clar.Support
open Finset Equiv Matching Bonds Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def leftSide : Sites I → Bool
  | .inl _ => true
  | .inr _ => false

theorem graph_colours (E : I → I → Prop) : Colours (graph E) leftSide := by
  intro i a e
  have k := e.2.1
  cases i <;> cases a <;> simp [graph,leftSide] at k ⊢

@[simp] theorem flipped_twice (x : Bits I) : flipped (flipped x) = x := by
  funext j
  cases j <;> simp [flipped]

def flipBits : Perm (Bits I) := ⟨flipped,flipped,flipped_twice,flipped_twice⟩

variable [Fintype I] {p : Perm I} {x : Bits I} {f : Bits I → ℂ}

theorem fits_partners :
    Fits univ (partners p) x ↔ fits p (flipped x) := by
  have neq (a b : Bool) : a ≠ b ↔ a = (!b) := by cases a <;> cases b <;> simp
  constructor
  · intro h i
    exact (neq _ _).mp (h (.inr i) (mem_univ _)).symm
  · rintro h (l | r) _
    · have k := h (p.symm l)
      simp only [flipped,Sum.elim_inl,Function.comp_apply,Sum.elim_inr,apply_symm_apply] at k
      exact (neq _ _).mpr k
    · exact ((neq _ _).mpr (h r)).symm

theorem admissible_iff : Admissible (graph E) univ x ↔
    ∃ P : Drawing E, fits P.val (flipped x) := by
  constructor
  · rintro ⟨q,h,t⟩
    obtain ⟨P,rfl⟩ := as_drawing h
    exact ⟨P,fits_partners.mp t⟩
  · rintro ⟨P,t⟩
    exact ⟨_,partners_cover P,fits_partners.mpr t⟩

theorem left_sign (x : Bits I) : signOf leftSide univ x = signed x := by
  simp [signOf,Fintype.prod_sum_type,leftSide,localSign,parity,signed]

@[simp] theorem sign_flip (x : Bits I) : signed (flipped x) = signed x := by
  rfl

theorem sign_cancel (x : Bits I) : signed x * signed x = 1 := by
  simpa only [sign_real] using sign_unit x

/-- The same signed bit swap converts physical to stored amplitudes and back. -/
def convert : (Bits I → ℂ) →ₗ[ℂ] (Bits I → ℂ) where
  toFun f x := signed x * f (flipped x)
  map_add' f g := by funext x;simp [mul_add]
  map_smul' c f := by funext x;simp [mul_left_comm]

theorem convert_apply (f : Bits I → ℂ) (x : Bits I) : convert f x = signed x * f (flipped x) :=
  rfl

@[simp] theorem convert_twice (f : Bits I → ℂ) : convert (convert f) = f := by
  funext x
  rw [convert_apply,convert_apply,flipped_twice,sign_flip,← mul_assoc,sign_cancel,one_mul]

theorem convert_inj : Function.Injective (convert (I := I)) :=
  Function.Involutive.injective convert_twice

theorem convert_norm (f : Bits I → ℂ) (x : Bits I) :
    Complex.normSq (convert f x) = Complex.normSq (f (flipped x)) := by
  rw [convert_apply,map_mul,sign_sq,one_mul]

theorem convert_canonical (p : Perm I) (x : Bits I) :
    convert (canonical leftSide univ (partners p)) x = if fits p x then 1 else 0 := by
  simp only [convert_apply,canonical,left_sign,fits_partners,flipped_twice,sign_flip,
    ← mul_assoc,sign_cancel,one_mul]

theorem convert_signal (a : Coeff E) :
    convert (signal E a) = ∑ P : Drawing E, a P • canonical leftSide univ (partners P.val) := by
  apply convert_inj
  rw [convert_twice,map_sum]
  funext x
  simp [signal_apply,Finset.sum_apply,convert_canonical]

/-- Physical amplitudes with one normalized spin-singlet per matched pair. -/
def synthesize (a : Coeff E) (x : Bits I) := ∑ P, a P * Bonds.bond P.val x

theorem synthesize_eq (a : Coeff E) :
    synthesize a = (Dimer.d^Fintype.card I) • convert (signal E a) := by
  funext x
  rw [synthesize,Pi.smul_apply,smul_eq_mul,convert_apply,signal_apply,mul_sum,mul_sum]
  apply sum_congr rfl
  intro P _
  rw [encoded]
  split <;> ring

theorem convert_synthesize (a : Coeff E) :
    convert (synthesize a) = (Dimer.d^Fintype.card I) • signal E a := by
  rw [synthesize_eq,map_smul,convert_twice]

theorem canonical_stored (P : Drawing E) :
    convert (canonical leftSide univ (partners P.val)) ∈ space E := by
  refine ⟨Pi.single P 1,?_⟩
  funext x
  rw [convert_canonical,signal_apply,sum_eq_single_of_mem P (mem_univ _)]
  · simp
  · intro Q _ ne
    simp [ne]

section
variable [DecidableEq I]

theorem signal_member (a : Coeff E) : convert (signal E a) ∈ span (graph E) univ := by
  rw [convert_signal]
  exact Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _
    ((partners_cover P).canonical_mem (graph_colours E))

theorem stored_iff : f ∈ span (graph E) univ ↔ convert f ∈ space E := by
  constructor
  · rw [orient_span (graph_colours E)]
    intro h
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨p,hp,rfl⟩ := h
      obtain ⟨P,rfl⟩ := as_drawing hp
      exact canonical_stored P
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add _ _ _ _ g h => rw [map_add];exact Submodule.add_mem _ g h
    | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h
  · rintro ⟨a,h⟩
    have t := signal_member a
    rwa [h,convert_twice] at t

theorem physical_iff : f ∈ span (graph E) univ ↔ ∃ a : Coeff E, synthesize a = f := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := stored_iff.mp h
    let d := Dimer.d ^ Fintype.card I
    have nd : d ≠ 0 := pow_ne_zero _ Dimer.d_ne
    refine ⟨d⁻¹ • a,convert_inj ?_⟩
    rw [convert_synthesize,map_smul,smul_inv_smul₀ nd,e]
  · rintro ⟨a,rfl⟩
    rw [synthesize_eq]
    exact Submodule.smul_mem _ _ (signal_member a)

end

theorem convert_energy (f : Bits I → ℂ) :
    Frame.energy (convert f) = Frame.energy f := by
  simp only [Frame.energy,convert_norm]
  exact Equiv.sum_comp flipBits (fun x => Complex.normSq (f x))

theorem convert_probability (f : Bits I → ℂ) (x : Bits I) :
    Frame.probability (convert f) x = Frame.probability f (flipped x) := by
  rw [Frame.probability,Frame.probability,convert_energy,convert_norm]

theorem physical_probability (a : Coeff E) (x : Bits I) :
    Frame.probability (synthesize a) x = prob (wave a) [] (pt (flipped x)) := by
  have n : Dimer.d ^ Fintype.card I ≠ 0 := pow_ne_zero _ Dimer.d_ne
  rw [synthesize_eq,Frame.rescale n,convert_probability,← wave_eval,reading]

assert_kernel_only admissible_iff
assert_kernel_only stored_iff
assert_kernel_only physical_iff
assert_kernel_only physical_probability
end
end TetraStereo.Clar.Support
