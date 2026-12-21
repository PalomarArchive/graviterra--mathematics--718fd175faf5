module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchPlan

@[expose] public section

/-! # Feedback cannot alter first-batch marginals -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] {r : Plan I Z}
  {M : Type*} [CommSemiring M]

theorem segment_product (pad : Z) (A : I → Bool) (y : I → Z) (f : I → Z → M) :
    (∑ z ∈ segment pad A y, ∏ i, f i (z i)) =
    ∏ i, ∑ t, if (if A i then t else pad) = y i then f i t else 0 := by
  rw [segment,sum_filter,Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : report pad A z = y
  · rw [ite_eq_left e]
    exact prod_congr rfl fun i _ => (ite_eq_left (show (if A i then z i else pad) = y i
      from congrFun e i)).symm
  rw [ite_eq_right e]
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  symm
  apply prod_eq_zero (mem_univ i)
  exact ite_eq_right h

theorem segment_preserved (pad : Z) (A : I → Bool) (y : I → Z)
    (f g : I → Z → M)
    (e : ∀ i, A i = true → f i = g i)
    (h : ∀ i, ∑ t, f i t = ∑ t, g i t) :
    (∑ z ∈ segment pad A y, ∏ i, f i (z i)) =
      ∑ z ∈ segment pad A y, ∏ i, g i (z i) := by
  rw [segment_product,segment_product]
  apply prod_congr rfl
  intro i _
  cases t : A i
  · simp only [Bool.false_eq_true,ite_false]
    by_cases p : pad = y i
    · simp only [p,ite_true,h]
    simp only [p,ite_false]
  rw [e i t]

def prior (F : I → Z → Bra) (z : I → Z) := ∏ i, weight (F i (z i))

omit [Fintype Z] [DecidableEq I] in
theorem prior_ge (F : I → Z → Bra) (z : I → Z) : 0 ≤ prior F z :=
  prod_nonneg fun _ _ => weight_ge _

theorem prior_unit {F : I → Z → Bra} (f : ∀ i, Frame (F i)) : ∑ z, prior F z = 1 := by
  have u : ∏ i, ∑ t, weight (F i t) = 1 := by simp only [fun i => (f i).mass,prod_const_one]
  rw [Fintype.prod_sum] at u
  exact u

theorem Plan.Valid.prior_preserved (h : r.Valid) (y : I → Z) :
    (∑ z ∈ r.stage y, prior (r.next y) z) =
      ∑ z ∈ r.stage y, prior r.initial z :=
  segment_preserved r.pad r.early y (fun i t => weight (r.next y i t))
    (fun i t => weight (r.initial i t)) (fun i a => by simp only [h.keep y i a])
      (fun i => ((h.frame y i).mass).trans (h.base i).mass.symm)

theorem Plan.Valid.total (h : r.Valid) : ∑ z, prior (r.setting z) z = 1 := by
  rw [r.reports prior,←prior_unit h.base,r.partition (prior r.initial)]
  exact sum_congr rfl fun y _ => h.prior_preserved y

assert_kernel_only Plan.Valid.total

end
end TetraStereo.Clar.Affinity.Batch
