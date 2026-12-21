module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchBound
public import TetraStereo.Combinatorics.UniversalMolClarHiddenOverlap

@[expose] public section

/-! # Factoring complete transcript segments across disjoint sextets -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {r : Plan (Sites I) Z}

theorem Layout.segment_total {M : Type*} [CommSemiring M]
    (pad : Z) (A : Sites I → Bool) (y : Sites I → Z)
    (T : Fin n → (Site → Z) → M) (U : J → (Bool → Z) → M) :
    (∑ z ∈ Batch.segment pad A y, (∏ k, T k ((l.groups z).1 k)) * (∏ j, U j ((l.groups z).2 j))) =
    (∏ k, ∑ t ∈ Batch.segment pad ((l.groups A).1 k) ((l.groups y).1 k), T k t) *
      (∏ j, ∑ u ∈ Batch.segment pad ((l.groups A).2 j) ((l.groups y).2 j), U j u) := by
  let T' k t := if report pad ((l.groups A).1 k) t = (l.groups y).1 k then T k t else 0
  let U' j u := if report pad ((l.groups A).2 j) u = (l.groups y).2 j then U j u else 0
  simp only [Batch.segment,sum_filter]
  apply Eq.trans _ (l.total T' U')
  refine sum_congr rfl fun z _ => ?_
  by_cases e : report pad A z = y
  · rw [ite_eq_left e]
    congr 1
    · exact prod_congr rfl fun k _ => (ite_eq_left (show
        report pad ((l.groups A).1 k) ((l.groups z).1 k) = (l.groups y).1 k
          from congrArg (fun y => (l.groups y).1 k) e)).symm
    exact prod_congr rfl fun j _ => (ite_eq_left (show
      report pad ((l.groups A).2 j) ((l.groups z).2 j) = (l.groups y).2 j
        from congrArg (fun y => (l.groups y).2 j) e)).symm
  rw [ite_eq_right e]
  obtain ⟨i,d⟩ := Function.ne_iff.mp e
  obtain ⟨⟨k,j⟩|⟨k,j⟩,rfl⟩ := l.sites.surjective i
  · have t : ∏ a, T' a ((l.groups z).1 a) = 0 :=
      prod_eq_zero (mem_univ k) (ite_eq_right fun eq => d (congrFun eq j))
    rw [t,zero_mul]
  have t : ∏ a, U' a ((l.groups z).2 a) = 0 :=
    prod_eq_zero (mem_univ k) (ite_eq_right fun eq => d (congrFun eq j))
  rw [t,mul_zero]

assert_kernel_only Layout.segment_total

end
end TetraStereo.Clar.Hidden
