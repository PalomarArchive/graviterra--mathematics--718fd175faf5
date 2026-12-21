module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchInsertion

@[expose] public section

/-! # A first batch has pairwise orthogonal directions -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

set_option maxHeartbeats 800000 in
theorem pair_zero {u : Rays} {i j : Site} (h : i ≠ j)
    (e : pure u ∅ {i,j} = 0) : inner (u i) (u j) = 0 := by
  rcases i with i|i <;> fin_cases i <;> rcases j with j|j <;> fin_cases j
  all_goals try exact (h rfl).elim
  all_goals
    simp [pure,D,value,slots,s₀,s₁,s₂,s₃,s₄,s₅,half_pair,half_one,half_single,inner] at e ⊢
    linarith only [e]

theorem Equal.perp {u : Rays} {A : Mask} (e : Equal A u) {i j : Site}
    (a : i ∈ A) (b : j ∈ A) (h : i ≠ j) : inner (u i) (u j) = 0 :=
  pair_zero h (e.first (T := {i,j}) (insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩))

def shift (A : Mask) := A.map move.symm.toEmbedding

theorem Equal.shifted {u : Rays} {A : Mask} (e : Equal A u) : Equal (shift A) (u ∘ move) := by
  refine ⟨fun i => e.unit _,fun T t => ?_⟩
  have q : Ordered A (T.map move.toEmbedding) := by
    simpa only [Ordered,shift,subset_map_symm,map_symm_subset] using t
  have w := e.zero _ q
  rw [probe,←D_turn] at w
  simpa only [probe,Function.comp_def,mem_map_equiv,Equiv.symm_apply_apply] using w

assert_kernel_only Equal.perp
assert_kernel_only Equal.shifted

end
end TetraStereo.Clar.Affinity.Batch
