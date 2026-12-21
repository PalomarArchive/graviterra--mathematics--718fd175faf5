module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchSegment

@[expose] public section

/-! # Postponed settings leave every prefix Born mass unchanged -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] {r : Plan I Z}
  {K : Type*} [Fintype K]

def pulse (F : I → Z → Bra) (x : I → Bool) (z : I → Z) := ∏ i, F i (z i) (x i)
def synthesis (F : I → Z → Bra) (p : K → I → Bool) (a : K → ℂ) (z : I → Z) :=
  ∑ j, a j * pulse F (p j) z

theorem Plan.Valid.cross (h : r.Valid) (y : I → Z) (x w : I → Bool) :
    (∑ z ∈ r.stage y, conj (pulse (r.next y) x z) * pulse (r.next y) w z) =
      ∑ z ∈ r.stage y, conj (pulse r.initial x z) * pulse r.initial w z := by
  simp only [pulse,map_prod,←prod_mul_distrib]
  exact segment_preserved r.pad r.early y
    (fun i t => conj (r.next y i t (x i)) * r.next y i t (w i))
    (fun i t => conj (r.initial i t (x i)) * r.initial i t (w i))
    (fun i a => by simp only [h.keep y i a])
    (fun i => (h.frame y i (x i) (w i)).trans (h.base i _ _).symm)

omit [Fintype Z] [DecidableEq I] in
theorem synthesis_square (F : I → Z → Bra) (p : K → I → Bool) (a : K → ℂ)
    (E : Finset (I → Z)) :
    (↑(∑ z ∈ E, Complex.normSq (synthesis F p a z)) : ℂ) =
      ∑ i, ∑ j, conj (a i)*a j * ∑ z ∈ E, conj (pulse F (p i) z) * pulse F (p j) z := by
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,synthesis,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => by rw [map_mul]; ring

theorem Plan.Valid.synthesis_mass (h : r.Valid) (y : I → Z) (p : K → I → Bool) (a : K → ℂ) :
    (∑ z ∈ r.stage y, Complex.normSq (synthesis (r.next y) p a z)) =
      ∑ z ∈ r.stage y, Complex.normSq (synthesis r.initial p a z) := by
  apply Complex.ofReal_injective
  simp only [synthesis_square,h.cross]

theorem Plan.Valid.law_unit {s : Plan Site Z} (h : s.Valid) (b : Bool) :
    ∑ z, law (s.setting z) b z = 1 := by
  have e (F : Site → Z → Bra) (z : Site → Z) :
      law F b z = Complex.normSq (synthesis F selected (fun i => coefficient b i.1) z) := by
    rw [law,observed_sum]
    rfl
  apply (s.reports (fun F => law F b)).trans
  rw [←law_total h.base b,s.partition (law s.initial b)]
  simp only [e,h.synthesis_mass]

assert_kernel_only Plan.Valid.synthesis_mass
assert_kernel_only Plan.Valid.law_unit

end
end TetraStereo.Clar.Affinity.Batch
