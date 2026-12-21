module

public import TetraStereo.Combinatorics.UniversalMolClarTwinAxis
public import TetraStereo.Combinatorics.UniversalMolClarTwinTable
public import TetraStereo.Combinatorics.UniversalMolClarStripeRank

@[expose] public section

/-! # Exact one-axis criterion for all complex mixtures in the matching span -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def AllCommon (A : Ens (Bits I) r) (B : Ens (Bits I) s) :=
  ∀ W, OneAxis W → Quantum.read A (effect W) = Quantum.read B (effect W)

variable [DecidableEq I]

theorem sample (A : Ens (Bits I) r) (z : Bits I) :
    (Stripe.sample (pt z) (Physical.portrait A) : ℂ) =
      gram A (Bonds.flipped z) (Bonds.flipped z) := by
  change ((MvPolynomial.eval (pt z) (Physical.portrait A)).re : ℂ) = _
  rw [Physical.portrait,Stripe.raw_eval _ _ (realGrid (point_grid z)),
    Complex.ofReal_re,row_mass]
  apply congrArg Complex.ofReal
  apply sum_congr rfl
  intro j _
  change Complex.normSq (Matching.outcomes (Physical.polynomial A j) z) = _
  rw [←Physical.corners,convert_norm]
  rfl

theorem sample_iff (A : Ens (Bits I) r) (B : Ens (Bits I) s) :
    (∀ z, Stripe.sample (pt z) (Physical.portrait A) =
      Stripe.sample (pt z) (Physical.portrait B)) ↔ SameZ A B := by
  constructor
  · intro eq z
    have t := congrArg Complex.ofReal (eq (Bonds.flipped z))
    rwa [sample,sample,flipped_twice] at t
  intro eq z
  apply Complex.ofReal_injective
  rw [sample,sample,eq]

/-- The entire library of common-axis experiments, even with different
axes on different copies, is sufficient for all real product responses. -/
def CommonSuffices (E : I → I → Prop) :=
  ∀ {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s}, Drawn E A → Drawn E B →
    Quantum.read A eye = 1 → Quantum.read B eye = 1 → AllCommon A B → SameReal A B

theorem criterion (c : Chart E) : CommonSuffices E ↔ Columns.Independent E := by
  rw [←Stripe.mixed_transfer c]
  constructor
  · intro h f p hf hp obs
    obtain ⟨r,A,a,m,rfl⟩ := Physical.realizes hf
    obtain ⟨s,B,b,n,rfl⟩ := Physical.realizes hp
    have z := (sample_iff A B).mp obs
    have eq := h a b m n ((same_axis a b).mpr z)
    exact (Physical.tables_iff c a m b n).mp eq.tables
  intro h r s A B a b m n eq
  have z := (same_axis a b).mp eq
  have e := h _ _ (Physical.represented a m) (Physical.represented b n)
    ((sample_iff A B).mpr z)
  exact (tables c a b).mp ((Physical.tables_iff c a m b n).mpr e)

/-- Except where the column criterion holds, the two-axis alphabet
of the fixed Pauli experiment is optimal. -/
theorem sharp (c : Chart E) (loss : ¬Columns.Independent E) :
    ¬CommonSuffices E ∧
    (∀ {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s}, Drawn E A → Drawn E B →
      ((∀ z, Quantum.read A (effect (Physical.setting (mask c) z)) =
        Quantum.read B (effect (Physical.setting (mask c) z))) ↔ SameReal A B)) := by
  refine ⟨mt (criterion c).mp loss,?_⟩
  intro r s A B a b
  rw [one_setting c a b,Physical.all_marginals,tables c a b]

assert_kernel_only sample_iff
assert_kernel_only criterion
assert_kernel_only sharp
end
end TetraStereo.Clar.Twin
