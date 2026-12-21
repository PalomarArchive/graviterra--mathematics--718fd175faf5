module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchAlternating

@[expose] public section

/-! # Two parallel batches cannot equalize the two hexagon branches -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
noncomputable section

abbrev canonical (A : Mask) : Prop :=
  A = ∅ ∨ A = {s₀} ∨ A = {s₀,s₁} ∨ A = {s₀,s₂} ∨ A = {s₀,s₃} ∨
  A = {s₀,s₁,s₂} ∨ A = {s₀,s₁,s₃} ∨ A = {s₀,s₁,s₄} ∨ A = {s₀,s₂,s₄}

local instance (A : Mask) : Decidable (canonical A) := by unfold canonical; infer_instance

theorem canonical_false {A : Mask} {u : Rays} (h : Equal A u) (e : canonical A) : False := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact empty_false h
  · exact single_false h
  · exact case01 h
  · exact case02 h
  · exact case03 h
  · exact case012 h
  · exact case013 h
  · exact case014 h
  exact case024 h

set_option maxHeartbeats 900000 in
theorem cyclic_cases (A : Mask) : A.card ≤ 3 →
    canonical A ∨ canonical (shift A) ∨ canonical (shift (shift A)) ∨
    canonical (shift (shift (shift A))) ∨ canonical (shift (shift (shift (shift A)))) ∨
    canonical (shift (shift (shift (shift (shift A))))) := by
  revert A
  decide +kernel

theorem no_equal (A : Mask) (u : Rays) : ¬ Equal A u := by
  intro h
  rcases cyclic_cases A h.size with e|e|e|e|e|e
  · exact canonical_false h e
  · exact canonical_false h.shifted e
  · exact canonical_false h.shifted.shifted e
  · exact canonical_false h.shifted.shifted.shifted e
  · exact canonical_false h.shifted.shifted.shifted.shifted e
  exact canonical_false h.shifted.shifted.shifted.shifted.shifted e

assert_kernel_only cyclic_cases
assert_kernel_only no_equal

end
end TetraStereo.Clar.Affinity.Batch
