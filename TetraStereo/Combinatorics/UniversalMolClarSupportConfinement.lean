module

public import TetraStereo.Combinatorics.UniversalMolClarSupportSignals
public import TetraStereo.Combinatorics.UniversalMolClarSupportEnsembles

@[expose] public section

/-! # Physical one-axis data confine a competing singlet to the matching span

At a chart every subnormalized competitor column has an expansion in
physical matching vectors. The result applies equally to arbitrarily
large ensembles and to a single pure ray. A second common X setting
makes the total-singlet assumption unnecessary.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum Matching Bonds Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s} {f g : Bits I → ℂ}

def Drawn (E : I → I → Prop) (A : Ens (Bits I) r) :=
  ∃ a : Fin r → Coeff E, ∀ j, synthesize (a j) = ket A j

theorem drawn_iff : Drawn E A ↔ InSpan (graph E) A := by
  constructor
  · rintro ⟨a,e⟩ j
    exact physical_iff.mpr ⟨a j,e j⟩
  · intro h
    choose a ha using fun j => physical_iff.mp (h j)
    exact ⟨a,ha⟩

theorem Drawn.stored (h : Drawn E A) : ∃ a : Fin r → Coeff E,
    ∀ j, signal E (a j) = convert (ket A j) := by
  have u := drawn_iff.mp h
  choose a ha using fun j => stored_iff.mp (u j)
  exact ⟨a,ha⟩

theorem Drawn.singlet (h : Drawn E A) : TotalSinglet A :=
  (drawn_iff.mp h).singlet

theorem drawn_test (c : Chart E) :
    Drawn E A ↔ TotalSinglet A ∧
      Only (fun x => ∃ P : Drawing E, fits P.val (flipped x)) A := by
  rw [drawn_iff,singles_iff (chart_two c)]
  simp only [Only,admissible_iff]

theorem drawn_test_x (c : Chart E) :
    Drawn E A ↔ Only (fun x => ∃ P : Drawing E, fits P.val (flipped x)) A ∧
      Only (fun x => magnet x = 0) (xSetting A) := by
  rw [drawn_iff,common_iff (chart_two c)]
  simp only [Only,admissible_iff]

theorem Drawn.confine (h : Drawn E A) (c : Chart E)
    (t : TotalSinglet B) (e : SameZ A B) : Drawn E B :=
  drawn_iff.mpr ((drawn_iff.mp h).confine (chart_two c) t e)

theorem Drawn.confine_x (h : Drawn E A) (c : Chart E)
    (z : SameZ A B) (x : SameX A B) : Drawn E B :=
  drawn_iff.mpr ((drawn_iff.mp h).confine_x (chart_two c) z x)

theorem drawn_vector :
    Drawn E (vector f) ↔ ∃ a : Coeff E, synthesize a = f := by
  rw [drawn_iff,inSpan_vector,physical_iff]

theorem drawn_target (a : Coeff E) : Drawn E (vector (synthesize a)) :=
  drawn_vector.mpr ⟨a,rfl⟩

omit [DecidableEq I] in
/-- The recovered pure coefficients are unique, including for graphs
with holes or multiple components. -/
theorem synthesize_inj (c : Chart E) : Function.Injective (synthesize (E := E)) := by
  intro a b e
  have u := congrArg convert e
  rw [convert_synthesize,convert_synthesize] at u
  exact signal_inj c (smul_right_injective _ (pow_ne_zero _ Dimer.d_ne) u)

theorem pure_test (c : Chart E) :
    (∃ a : Coeff E, synthesize a = f) ↔
      Invariant f ∧ ∀ x, f x ≠ 0 → ∃ P : Drawing E, fits P.val (flipped x) := by
  rw [← physical_iff,chart_support c]
  simp only [Supported,admissible_iff]

theorem pure_confine (c : Chart E) (a : Coeff E) (t : Invariant g)
    (z : ∀ x, Complex.normSq (synthesize a x) = Complex.normSq (g x)) :
    ∃! b : Coeff E, synthesize b = g := by
  obtain ⟨b,e⟩ := drawn_vector.mp
    ((drawn_target a).confine c (total_vector.mpr t) (labelled_z.mpr z))
  exact ⟨b,e,fun y h => synthesize_inj c (h.trans e.symm)⟩

theorem pure_confine_x (c : Chart E) (a : Coeff E)
    (z : ∀ x, Complex.normSq (synthesize a x) = Complex.normSq (g x))
    (u : ∀ x, Complex.normSq (inX (synthesize a) x) = Complex.normSq (inX g x)) :
    ∃! b : Coeff E, synthesize b = g := by
  obtain ⟨b,e⟩ := drawn_vector.mp
    ((drawn_target a).confine_x c (labelled_z.mpr z) (labelled_x.mpr u))
  exact ⟨b,e,fun y h => synthesize_inj c (h.trans e.symm)⟩

/-- A single equivalent condition for any competing physical ray.
The input is the full Z table. A selected subpanel need not force
vanishing outside the admissible words. -/
theorem pure_fiber (c : Chart E) (h : f ∈ span (graph E) univ)
    (z : SameZ (vector f) (vector g)) :
    Invariant g ↔ convert g ∈ space E := by
  rw [← stored_iff]
  exact ⟨fun t => Support.confine_pure (chart_two c) h t (labelled_z.mp z),
    member_invariant⟩

assert_kernel_only drawn_test
assert_kernel_only drawn_test_x
assert_kernel_only Drawn.confine
assert_kernel_only Drawn.confine_x
assert_kernel_only pure_confine
assert_kernel_only pure_confine_x
assert_kernel_only pure_fiber
end
end TetraStereo.Clar.Support
