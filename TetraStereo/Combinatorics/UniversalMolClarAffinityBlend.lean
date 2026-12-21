module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityFifteen

@[expose] public section

/-! # Canceling the interference by a five-to-three change of measure -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def blend (F : Site → Z → Bra) (z : Site → Z) := (5*law F false z + 3*law F true z)/8

omit [Fintype Z] in
theorem blend_equal (F : Site → Z → Bra) (z : Site → Z) :
    blend F z = (draw F false z + draw F true z)/2 := by
  apply Complex.ofReal_injective
  simp only [blend,draw,law,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.normSq_eq_conj_mul_self,plus_square,minus_square]
  ring

theorem blend_score (F : Site → Z → Bra) (g : (Site → Z) → ℝ) :
    ex (blend F) g = (5*avg F false g + 3*avg F true g)/8 := by
  simp only [ex,blend,avg,sum_div,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem blend_unit (f : ∀ i, Frame (F i)) : ∑ z, blend F z = 1 := by
  simp only [blend,←sum_div,sum_add_distrib,←mul_sum,law_total f]
  norm_num

theorem blend_draw (F : Site → Z → Bra) (g : (Site → Z) → ℝ) :
    ex (blend F) g = (ex (draw F false) g + ex (draw F true) g)/2 := by
  simp only [ex,blend_equal,sum_div,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem transport (F : Site → Z → Bra) (e : (Site → Z) ≃ (Twin Z × Twin Z × Twin Z))
    (b : Bool) (p q r : Pair)
    (u : ∀ z, draw F b z =
      coupled F p (e z).1 * coupled F q (e z).2.1 * coupled F r (e z).2.2)
    (v : ∀ z, score F z = paths F p q r (e z).1 (e z).2.1 (e z).2.2) :
    ex (draw F b) (fun z => score F z ^ 2) =
      trio (coupled F p) (coupled F q) (coupled F r) (fun x y z => paths F p q r x y z ^ 2) := by
  let H (t : Twin Z × Twin Z × Twin Z) :=
    coupled F p t.1 * coupled F q t.2.1 * coupled F r t.2.2 * paths F p q r t.1 t.2.1 t.2.2 ^ 2
  refine Eq.trans ?_ ((Equiv.sum_comp e H).trans ?_)
  · exact sum_congr rfl fun z _ => by simp only [H,u,v]
  simp only [trio,ex,Fintype.sum_prod_type,H,mul_sum,mul_assoc]

theorem blend_cost (f : ∀ i, Frame (F i)) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (t : 8*c*d = 3) : ex (blend F) (fun z => score F z ^ 2) ≤
      (cycleCost F c d p₀ p₂ p₄ + cycleCost F c d p₁ p₃ p₅)/2 := by
  rw [blend_draw,transport F evenPairs false p₀ p₂ p₄ (even_draw F) (even_score F),
    transport F oddPairs true p₁ p₃ p₅ (odd_draw F) (odd_score F)]
  exact div_le_div_of_nonneg_right (add_le_add
    (cycle_bound f hc hd t _ _ _) (cycle_bound f hc hd t _ _ _)) (by norm_num)

assert_kernel_only blend_cost

end
end TetraStereo.Clar.Affinity.Cyclic
