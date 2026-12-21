module

public import TetraStereo.Combinatorics.UniversalMolClarSolid
public import TetraStereo.Combinatorics.UniversalMolClarDiskCheck

@[expose] public section

/-! # Kernel-checked cell sets and exterior walks on the two examples -/
namespace TetraStereo.Clar
open Hex

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Patch28
def cells : Finset Point := ([(-2, -1), (-2, 0), (-1, -2), (-1, -1), (-1, 0), (0, -2), (0, -1), (1, -1)] : List Point).toFinset
def rimPath : List (Idx ⊕ Idx) := [.inr 0, .inl 1, .inr 1, .inl 2, .inr 4, .inl 6, .inr 8, .inl 9, .inr 11, .inl 12, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 10, .inr 9, .inl 7, .inr 5, .inl 3, .inr 2, .inl 0]

local instance : DecidableRel G.edge := fun i j => inferInstanceAs (Decidable (j ∈ G.right i))
theorem disk : Solid chart cells := by
  refine certify rimPath 4 ?_ ?_ ?_ ?_ ?_ ?_
  · unfold BoundaryCells
    constructor <;> unfold Patch.edge <;> decide +kernel
  · unfold ConvexRows
    decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [← List.mem_toFinset]; decide +kernel
  · simp only [← List.mem_toFinset]; decide +kernel

assert_kernel_only disk

end Patch28
namespace Patch50
def cells : Finset Point := ([(-3, -1), (-3, 0), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, -3), (0, -2), (0, -1), (0, 0), (1, -3), (1, -2)] : List Point).toFinset
def rimPath : List (Idx ⊕ Idx) := [.inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 3, .inr 6, .inl 8, .inr 11, .inl 13, .inr 16, .inl 18, .inr 21, .inl 22, .inr 20, .inl 21, .inr 24, .inl 24, .inr 23, .inl 23, .inr 22, .inl 19, .inr 17, .inl 14, .inr 12, .inl 9, .inr 7, .inl 4, .inr 3, .inl 0]

local instance : DecidableRel G.edge := fun i j => inferInstanceAs (Decidable (j ∈ G.right i))
theorem disk : Solid chart cells := by
  refine certify rimPath 4 ?_ ?_ ?_ ?_ ?_ ?_
  · unfold BoundaryCells
    constructor <;> unfold Patch.edge <;> decide +kernel
  · unfold ConvexRows
    decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [← List.mem_toFinset]; decide +kernel
  · simp only [← List.mem_toFinset]; decide +kernel

assert_kernel_only disk

end Patch50
end TetraStereo.Clar
