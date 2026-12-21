module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchBoundary

@[expose] public section

/-! # Matching the six-site contraction to Born probabilities -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def point (i : Site) (q : Bra) := if isLeft i then ket (mirror q) else ket q

theorem point_sum {a : Z → Bra} (h : Frame a) (i : Site) : ∑ v, point i (a v) = 1 := by
  ext u w
  cases p : isLeft i
  · simp only [point,p,Bool.false_eq_true,ite_false,ket,rank,Matrix.sum_apply,
      Matrix.of_apply,Matrix.one_apply]
    simp_rw [mul_comm (a _ _)]
    rw [h]
    simp only [eq_comm]
  simp [point,p,ket,rank,Matrix.sum_apply,Matrix.one_apply,mirror,h _ _]

omit [Fintype Z] in
theorem point_value (F : Site → Z → Bra) (z : Site → Z) :
    D (fun i => point i (F i (z i))) =
      (term F false z * conj (term F true z)).re -
        (Complex.normSq (term F false z) + Complex.normSq (term F true z))/8 := by
  rw [D,term_links,term_links,Fin.prod_univ_three,Fin.prod_univ_three]
  exact evaluate (F s₀ (z s₀)) (F s₁ (z s₁)) (F s₂ (z s₂)) (F s₃ (z s₃))
    (F s₄ (z s₄)) (F s₅ (z s₅))

omit [Fintype Z] in
theorem born (F : Site → Z → Bra) (z : Site → Z) :
    D (fun i => point i (F i (z i))) = 15/4 * (law F false z - law F true z) := by
  have e (b) : law F b z = (conj (block F b z) * block F b z).re := by
    simp only [law,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  rw [point_value,e,e,plus_square,minus_square]
  have u : (20:ℂ)⁻¹ = ((20:ℝ)⁻¹ : ℝ) := by simp
  have v : (12:ℂ)⁻¹ = ((12:ℝ)⁻¹ : ℝ) := by simp
  rw [u,v]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.sub_re,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

assert_kernel_only born

end
end TetraStereo.Clar.Affinity.Batch
