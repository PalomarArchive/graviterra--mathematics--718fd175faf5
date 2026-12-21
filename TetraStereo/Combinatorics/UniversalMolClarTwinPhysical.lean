module

public import TetraStereo.Combinatorics.UniversalMolClarTwinReadout

@[expose] public section

/-! # Two-axis readout of arbitrary physical matching ensembles -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum Support Matching
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

omit [Fintype I] in
theorem real_lab {W : Row (Sites I)} (h : IsReal W) : IsReal (lab W) := by
  intro i b
  cases i <;> cases b <;> simp [lab,h _ _]

def frequency (t : ℝ) (c : Chart E) (A : Ens (Bits I) r) (z : Bits I) :=
  ∑ j, Complex.normSq (dot (physical t c z) (ket A j))

theorem frequency_eq (t : ℝ) (c : Chart E) (A : Ens (Bits I) r) (z : Bits I) :
    Quantum.read A (effect (physical t c z)) = (frequency t c A z : ℂ) :=
  read_effect _ _

/-- The full family of real product-probe responses in physical coordinates. -/
def SameReal (A : Ens (Bits I) r) (B : Ens (Bits I) s) :=
  ∀ W, IsReal W → Quantum.read A (effect W) = Quantum.read B (effect W)

theorem SameReal.frequency (t : ℝ) (c : Chart E) (h : SameReal A B) :
    Twin.frequency t c A = Twin.frequency t c B := by
  funext z
  apply Complex.ofReal_injective
  rw [←frequency_eq,←frequency_eq]
  exact h _ (real_lab (real_basis _ _ _))

theorem expansion (h : Drawn E A) :
    ∃ p, Generated E p ∧ traceZ p = (energy A : ℂ) ∧
      ∀ W, IsReal W → Quantum.read A (effect (lab W)) = Product.intensity W p := by
  obtain ⟨a,ha⟩ := h.stored
  let V (j : Fin r) := wave (a j)
  have thin (j) : Thin (V j) := Columns.thin (wave_in _)
  have eq (j) : convert (ket A j) = outcomes (V j) := (ha j).symm.trans (wave_eval _).symm
  refine ⟨Stripe.raw V,Columns.in_span _ (fun j => wave_in (a j)),?_,?_⟩
  · rw [Stripe.raw_mass]
    apply congrArg Complex.ofReal
    have t (j) : total (V j) = ∑ z, Complex.normSq (ket A j z) := by
      change (∑ z, Complex.normSq (outcomes (V j) z)) = _
      rw [←eq j]
      simp only [convert_norm]
      exact Equiv.sum_comp flipBits (fun z => Complex.normSq (ket A j z))
    simp only [t,energy,ket]
    rw [sum_comm]
  intro W hw
  rw [lab_born hw thin eq,Product.born hw thin,Product.ensemble hw thin]

theorem extraction (a : Drawn E A) (b : Drawn E B)
    (criterion : ∀ f h, Generated E f → Generated E h →
      traceZ f = (energy A : ℂ) → traceZ h = (energy B : ℂ) →
      (∀ z, Product.intensity (basis t c z) f = (frequency t c A z : ℂ)) →
      (∀ z, Product.intensity (basis t c z) h = (frequency t c B z : ℂ)) → f = h) :
    SameReal A B := by
  obtain ⟨f,hf,tf,af⟩ := expansion a
  obtain ⟨h,hh,th,bh⟩ := expansion b
  have eq : f = h := by
    apply criterion f h hf hh tf th
    · exact fun z => (af _ (real_basis _ _ _)).symm.trans (frequency_eq _ _ _ _)
    exact fun z => (bh _ (real_basis _ _ _)).symm.trans (frequency_eq _ _ _ _)
  intro W real
  rw [←lab_lab W,af _ (real_lab real),bh _ (real_lab real),eq]

theorem measured (ht : t ≠ 0) (c : Chart E) (a : Drawn E A) (b : Drawn E B) :
    frequency t c A = frequency t c B ↔ SameReal A B := by
  refine ⟨fun eq => extraction (t := t) (c := c) a b ?_,SameReal.frequency t c⟩
  intro f h hf hh _ _ x y
  exact determined ht c hf hh fun z => by rw [x,y,eq]

theorem selected_measurements (ht : t ≠ 0) (c : Chart E) :
    ∃ U : Finset (Bits I), U.card = Fintype.card (Double E) - 1 ∧
      ∀ {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s}, Drawn E A → Drawn E B →
        energy A = energy B →
        ((∀ z ∈ U, frequency t c A z = frequency t c B z) ↔ SameReal A B) := by
  obtain ⟨U,len,ok⟩ := selected ht c
  refine ⟨U,len,?_⟩
  intro r s A B a b mass
  refine ⟨fun eq => extraction (t := t) (c := c) a b ?_,fun eq z _ => congrFun (eq.frequency t c) z⟩
  intro f h hf hh tf th x y
  exact ok f h hf hh (by rw [tf,th,mass]) fun z hz => by rw [x,y,eq z hz]

assert_kernel_only frequency_eq
assert_kernel_only expansion
assert_kernel_only measured
assert_kernel_only selected_measurements
end
end TetraStereo.Clar.Twin
