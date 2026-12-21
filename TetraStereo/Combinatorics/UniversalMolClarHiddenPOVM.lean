module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenLaboratory
public import TetraStereo.Combinatorics.UniversalMolClarSpectralFactor

@[expose] public section

/-! # Every finite one-spin POVM admits a two-row refinement -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I Z : Type*} [Fintype I] [Fintype Z] {M : Sites I → Z → Quantum.Obs Bool}

open scoped ComplexOrder

def POVM (M : Z → Obs Bool) : Prop :=
  (∀ z, (Matrix.of (M z)).PosSemidef) ∧ ∑ z, M z = eye

theorem positive {A : Obs Bool} (p : (Matrix.of A).PosSemidef) :
    ∃ f : Fin 2 → Bra, ∀ x y, A x y = ∑ t, conj (f t x) * f t y := by
  have r : (Matrix.of A).rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width (Matrix.of A)
  obtain ⟨B,h⟩ := Spectral.positive_factor_iff.mp ⟨p,r⟩
  refine ⟨fun t x => conj (B x t),?_⟩
  intro x y
  have e := congrArg (fun W : Matrix Bool Bool ℂ => W x y) h
  simpa only [Matrix.of_apply,Spectral.density_apply,Inertia.gram,
    starRingEnd_self_apply,mul_comm] using e

theorem POVM.refine {N : Z → Obs Bool} (h : POVM N) :
    ∃ f : Z × Fin 2 → Bra, Frame f ∧
      ∀ z x y, N z x y = ∑ t, conj (f (z,t) x) * f (z,t) y := by
  choose B e using fun z => positive (h.1 z)
  refine ⟨fun p => B p.1 p.2,?_,e⟩
  intro x y
  rw [Fintype.sum_prod_type]
  simp only [←e]
  have t := congrFun (congrFun h.2 x) y
  by_cases xy : x = y <;> simpa only [Finset.sum_apply,eye,xy,↓reduceIte] using t

def record (M : Sites I → Z → Obs Bool) (v : Bits I → ℂ) (z : Sites I → Z) : ℝ :=
  (read (vector v) (tens (fun i => M i (z i)))).re

def finer {V : Type*} : ((V → Z) × (V → Fin 2)) ≃ (V → Z × Fin 2) where
  toFun p i := (p.1 i,p.2 i)
  invFun t := (fun i => (t i).1,fun i => (t i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem refined (h : ∀ i, POVM (M i)) :
    ∃ F : Sites I → Z × Fin 2 → Bra, (∀ i, Frame (F i)) ∧
      ∀ v z, record M v z = ∑ t, table F v (finer (z,t)) := by
  choose F g p using fun i => (h i).refine
  refine ⟨F,g,?_⟩
  intro v z
  have e : tens (fun i => M i (z i)) = ∑ t, Product.effect (row F (finer (z,t))) := by
    funext x y
    simp only [tens,p,Fintype.prod_sum,Finset.sum_apply,Product.effect,row,map_prod,←prod_mul_distrib]
    rfl
  simp only [record,e,read_vector,form_sum,Complex.re_sum,Product.form_effect,
    table,observed_dot,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

assert_kernel_only refined

end
end TetraStereo.Clar.Hidden
