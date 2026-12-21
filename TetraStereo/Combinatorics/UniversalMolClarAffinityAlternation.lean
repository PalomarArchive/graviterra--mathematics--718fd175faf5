module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityCycle
public import TetraStereo.Combinatorics.UniversalMolClarAffinityPalette

@[expose] public section

/-! # Bell-link products on the two alternating edge sets -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

abbrev s₀ : Site := .inl 0
abbrev s₁ : Site := .inr 0
abbrev s₂ : Site := .inl 1
abbrev s₃ : Site := .inr 1
abbrev s₄ : Site := .inl 2
abbrev s₅ : Site := .inr 2

abbrev p₀ : Pair := (s₀,s₁)
abbrev p₁ : Pair := (s₁,s₂)
abbrev p₂ : Pair := (s₂,s₃)
abbrev p₃ : Pair := (s₃,s₄)
abbrev p₄ : Pair := (s₄,s₅)
abbrev p₅ : Pair := (s₅,s₀)

def draw (F : Site → Z → Bra) (b : Bool) (z : Site → Z) :=
  Complex.normSq (term F b z) / 8

def view (p : Pair) (z : Site → Z) : Twin Z := (z p.1,z p.2)

omit [Fintype Z] in
theorem bell (F : Site → Z → Bra) (a b : Tri) (u v : Z) :
    Complex.normSq (link (F (.inr a) u) (F (.inl b) v)) =
      2 * coupled F (.inr a,.inl b) (u,v) := by
  have e := mixed_inner (.inr a) (.inl b) (F (.inr a) u) (F (.inl b) v)
  simp only [isLeft,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false] at e
  rw [link_norm,←e]
  simp only [coupled,plain,single,chord,dot]
  ring

omit [Fintype Z] in
theorem coupled_swap (F : Site → Z → Bra) (i j : Site) (u v : Z) :
    coupled F (i,j) (u,v) = coupled F (j,i) (v,u) := by
  simp only [coupled,plain,chord]
  rw [dot_swap,mul_comm (single _ _ _)]

omit [Fintype Z] in
theorem even_draw (F : Site → Z → Bra) (z : Site → Z) :
    draw F false z =
      coupled F p₀ (view p₀ z) * coupled F p₂ (view p₂ z) * coupled F p₄ (view p₄ z) := by
  rw [draw,term_links,Fin.prod_univ_three]
  simp only [Complex.normSq_mul,bell,step,Bool.false_eq_true,ite_false,Equiv.refl_apply]
  rw [coupled_swap F (.inr 0),coupled_swap F (.inr 1),coupled_swap F (.inr 2)]
  simp only [view,p₀,p₂,p₄,s₀,s₁,s₂,s₃,s₄,s₅]
  ring

omit [Fintype Z] in
theorem odd_draw (F : Site → Z → Bra) (z : Site → Z) :
    draw F true z =
      coupled F p₁ (view p₁ z) * coupled F p₃ (view p₃ z) * coupled F p₅ (view p₅ z) := by
  rw [draw,term_links,Fin.prod_univ_three]
  simp only [Complex.normSq_mul,bell]
  rw [show step true 0 = 1 from rfl,show step true 1 = 2 from rfl,show step true 2 = 0 from rfl]
  simp only [view,p₁,p₃,p₅,s₀,s₁,s₂,s₃,s₄,s₅]
  ring

assert_kernel_only even_draw
assert_kernel_only odd_draw

end
end TetraStereo.Clar.Affinity.Cyclic
