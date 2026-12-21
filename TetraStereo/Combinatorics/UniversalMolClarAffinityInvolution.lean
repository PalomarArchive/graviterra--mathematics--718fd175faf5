module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTraceless

@[expose] public section

/-! # Odd products of centered outputs vanish exactly -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

abbrev Label := Bool × Seed

def reverseChoice : Label ≃ Label := Equiv.prodCongr (Equiv.refl _) invert

def selected (m : Label) := pattern m.1 m.2

def contribution (F : Site → Z → Bra) (b : Bool) (m : Label) (z : Site → Z) :=
  coefficient b m.1 * channel F (selected m) z

def component (F : Site → Z → Bra) (g : Site → Z → ℝ) (b : Bool) (m n : Label) :=
  coefficient b m.1 * coefficient b n.1 *
    ∏ i, localOp (F i) (g i) (selected m i) (selected n i)

omit [Fintype Z] in
theorem observed_sum (b : Bool) (z : Site → Z) :
    block F b z = ∑ m, contribution F b m z := by
  rw [expansion,Fintype.sum_prod_type]
  simp only [contribution,selected,term,mul_sum]

theorem component_sum (g : Site → Z → ℝ) (b : Bool) :
    ((∑ z, law F b z * ∏ i, g i (z i) : ℝ) : ℂ) = ∑ m, ∑ n, component F g b m n := by
  have e (z) : (law F b z : ℂ) = ∑ m, ∑ n,
      conj (contribution F b m z) * contribution F b n z := by
    rw [law,Complex.normSq_eq_conj_mul_self,observed_sum,map_sum,sum_mul]
    simp only [mul_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,e,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [component]
  unfold localOp
  rw [Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [contribution,map_mul,coefficient_real,channel,map_prod,prod_mul_distrib]
  ring

structure OddTest (F : Site → Z → Bra) (g : Site → Z → ℝ) : Prop where
  witness : ∃ q : Site → ℂ, (∏ i, q i) = -1 ∧ ∀ i a b,
    localOp (F i) (g i) (!b) (!a) = q i * bitSign a * bitSign b * localOp (F i) (g i) a b

theorem OddTest.cancel {g : Site → Z → ℝ} (h : OddTest F g) (b : Bool) (m n : Label) :
    component F g b (reverseChoice n) (reverseChoice m) = -component F g b m n := by
  obtain ⟨q,d,e⟩ := h.witness
  have a (m : Label) (i : Site) : selected (reverseChoice m) i = !selected m i :=
    invert_pattern m.1 m.2 i
  have s (m : Label) : ∏ i, bitSign (selected m i) = 1 := sign_pattern _ _
  have t (m : Label) : (reverseChoice m).1 = m.1 := rfl
  simp only [component,a,t,e,prod_mul_distrib,s,d]
  ring

theorem OddTest.zero {g : Site → Z → ℝ} (h : OddTest F g) (b : Bool) :
    ∑ z, law F b z * ∏ i, g i (z i) = 0 := by
  have j : (∑ m, ∑ n, component F g b m n) =
      -(∑ m, ∑ n, component F g b m n) := by
    conv_lhs =>
      rw [←Equiv.sum_comp reverseChoice]
      enter [2,m]
      rw [←Equiv.sum_comp reverseChoice]
    rw [sum_comm]
    simp only [h.cancel,sum_neg_distrib]
  apply Complex.ofReal_injective
  rw [component_sum,Complex.ofReal_zero]
  linear_combination j/2

assert_kernel_only OddTest.zero

end
end TetraStereo.Clar.Affinity
