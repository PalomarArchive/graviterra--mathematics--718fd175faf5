module

public import TetraStereo.Combinatorics.UniversalMolClarTwinPhysical
public import TetraStereo.Combinatorics.UniversalMolClarRealOrder
public import TetraStereo.Combinatorics.UniversalMolClarSupportWitness

@[expose] public section

/-! # Pauli words and unrestricted-rank rivals -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem words : SameReal A B ↔ ∀ w, RealWord w → table A w = table B w := by
  constructor
  · intro h
    apply grid_iff.mpr
    intro z hz
    let W : Row (Sites I) := fun i b => slot b (z i)
    have real : IsReal W := by
      intro i b
      cases b <;> simp [W,slot,realGrid hz i,map_ofNat]
    have eq : effect W = tens (proj ∘ z) := by
      funext x y
      simp only [effect,tens,Function.comp_apply,proj,W,map_prod,prod_mul_distrib]
    rw [←eq]
    exact h _ real
  intro h W real
  let V : Sites I → Obs Bool := fun i b d => conj (W i b) * W i d
  have sym (i) : Quantum.Sym (V i) := by
    rw [Quantum.Sym]
    simp [V,real _ _,mul_comm]
  have eq : effect W = tens V := by
    funext x y
    simp only [effect,tens,V,map_prod,prod_mul_distrib]
  rw [eq]
  exact sym_eq h V sym

theorem real_ray {f : Bits I → ℂ} (re : RealRay f) (eq : SameReal (Quantum.vector f) B) :
    gram (Quantum.vector f) = gram B := by
  obtain ⟨u,hu,real⟩ := re
  rw [←phase_gram f hu]
  apply real_unique (show RealVec (u • f) from real)
  apply words.mp
  intro W hw
  have h := eq W hw
  rw [Quantum.read,Quantum.read] at h ⊢
  rw [phase_gram f hu]
  exact h

theorem real_identified {f : Bits I → ℂ} (ht : t ≠ 0) (c : Chart E)
    (a : Drawn E (Quantum.vector f)) (b : Drawn E B) (real : RealRay f)
    (obs : frequency t c (Quantum.vector f) = frequency t c B) :
    gram (Quantum.vector f) = gram B :=
  real_ray real ((measured ht c a b).mp obs)

theorem certified [DecidableEq I] (ht : t ≠ 0) (c : Chart E)
    (a : Drawn E A) (z : leak (Admissible (graph E) univ) B + imbalance B = 0)
    (obs : frequency t c A = frequency t c B) : SameReal A B :=
  (measured ht c a ((chart_test c).mpr z)).mp obs

theorem certified_real [DecidableEq I] {f : Bits I → ℂ} (ht : t ≠ 0) (c : Chart E)
    (a : Drawn E (Quantum.vector f)) (real : RealRay f)
    (z : leak (Admissible (graph E) univ) B + imbalance B = 0)
    (obs : frequency t c (Quantum.vector f) = frequency t c B) :
    gram (Quantum.vector f) = gram B :=
  real_ray real (certified ht c a z obs)

assert_kernel_only words
assert_kernel_only real_identified
assert_kernel_only certified
assert_kernel_only certified_real
end
end TetraStereo.Clar.Twin
