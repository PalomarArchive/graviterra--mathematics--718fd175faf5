module

public import TetraStereo.Combinatorics.UniversalMolClarBudget
public import TetraStereo.Combinatorics.UniversalMolClarCircle

@[expose] public section

/-! # Two complete capacity certificates, independent of the forcing theorem

All matching, coloring, walk and weight checks use kernel reduction.
The larger example uses the exact adjacency of the circle obstruction.
-/
namespace TetraStereo.Clar
open Finset Equiv

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Patch28
abbrev Idx := Fin 14

def G : Patch Idx where
  right := ![[0, 1],
    [1, 2],
    [0, 3, 4],
    [1, 4, 5],
    [2, 5, 6],
    [3, 7],
    [4, 7, 8],
    [5, 8, 9],
    [6, 9],
    [7, 10],
    [8, 10, 11],
    [9, 11, 12],
    [11, 13],
    [12, 13]]
  left := ![[0, 2],
    [0, 1, 3],
    [1, 4],
    [2, 5],
    [2, 3, 6],
    [3, 4, 7],
    [4, 8],
    [5, 6, 9],
    [6, 7, 10],
    [7, 8, 11],
    [9, 10],
    [10, 11, 12],
    [11, 13],
    [12, 13]]
  price := ![2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1]
def L : Idx → Point := ![(-2, 0), (-1, -1), (0, -2), (-2, 1), (-1, 0), (0, -1), (1, -2), (-1, 1), (0, 0), (1, -1), (0, 1), (1, 0), (2, -1), (2, 0)]
def R : Idx → Point := ![(-2, -1), (-1, -2), (-2, 0), (-1, -1), (0, -2), (-2, 1), (-1, 0), (0, -1), (1, -2), (-1, 1), (0, 0), (1, -1), (1, 0), (2, -1)]
def chart : Chart G.edge where
  L := L
  R := R
  li := by
    have h : ∀ i j, L i = L j → i = j := by decide +kernel
    exact fun {i j} => h i j
  ri := by
    have h : ∀ i j, R i = R j → i = j := by decide +kernel
    exact fun {i j} => h i j
  near := by unfold Patch.edge Neighbor; decide +kernel

def P : Perm Idx where
  toFun := ![0, 2, 4, 1, 5, 3, 7, 9, 6, 10, 8, 11, 13, 12]
  invFun := ![0, 3, 1, 5, 2, 4, 8, 6, 10, 7, 9, 11, 13, 12]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
def Q : Perm Idx where
  toFun := ![1, 2, 0, 4, 6, 3, 8, 5, 9, 7, 10, 12, 11, 13]
  invFun := ![2, 0, 1, 5, 3, 7, 4, 9, 6, 8, 10, 12, 11, 13]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
def region : Idx → Option (Fin 4) := ![some 0, none, some 0, some 0, some 1, none, some 2, some 1, some 1, some 2, some 2, some 3, some 3, some 3]

theorem lower : Sextets G.edge 4 := by
  refine ⟨P,Q,region,?_,?_,?_,?_,?_⟩
  · unfold Allowed Patch.edge; decide +kernel
  · unfold Allowed Patch.edge; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upper (n : ℕ) (s : Pack G.edge n) : n ≤ 4 := by
  have mirror : G.mirrored := by unfold Patch.mirrored; decide +kernel
  have bound := s.budget mirror 5 4 (by decide +kernel)
  have total : ∑ i, G.price i = 18 := by decide +kernel
  rw [total] at bound
  omega

theorem clar : Sextets G.edge 4 ∧ ∀ n, Sextets G.edge n → n ≤ 4 :=
  ⟨lower, fun n h => upper n h.pack⟩

theorem sharp : Capacity G.edge 4 := capacity chart lower.pack upper

assert_kernel_only clar
assert_kernel_only upper
assert_kernel_only sharp
end Patch28

namespace Patch50
abbrev Idx := Fin 25

def G : Patch Idx where
  right := Circle.neighbors
  left := ![[0, 3],
    [0, 1, 4],
    [1, 2, 5],
    [2, 6],
    [3, 7],
    [3, 4, 8],
    [4, 5, 9],
    [5, 6, 10],
    [6, 11],
    [7, 8, 12],
    [8, 9, 13],
    [9, 10, 14],
    [10, 11, 15],
    [11, 16],
    [12, 17],
    [12, 13, 18],
    [13, 14, 19],
    [14, 15, 20],
    [15, 16, 21],
    [17, 18, 22],
    [18, 19, 23],
    [19, 20, 24],
    [20, 21],
    [22, 23],
    [23, 24]]
  price := ![2, 2, 2, 3, 5, 3, 5, 2, 5, 5, 2, 3, 4, 2, 3, 5, 2, 2, 4, 4, 3, 2, 2, 4, 2]
def L : Idx → Point := ![(-3, 0), (-2, -1), (-1, -2), (0, -3), (-3, 1), (-2, 0), (-1, -1), (0, -2), (1, -3), (-2, 1), (-1, 0), (0, -1), (1, -2), (2, -3), (-2, 2), (-1, 1), (0, 0), (1, -1), (2, -2), (-1, 2), (0, 1), (1, 0), (2, -1), (0, 2), (1, 1)]
def R : Idx → Point := ![(-3, -1), (-2, -2), (-1, -3), (-3, 0), (-2, -1), (-1, -2), (0, -3), (-3, 1), (-2, 0), (-1, -1), (0, -2), (1, -3), (-2, 1), (-1, 0), (0, -1), (1, -2), (2, -3), (-2, 2), (-1, 1), (0, 0), (1, -1), (2, -2), (-1, 2), (0, 1), (1, 0)]
def chart : Chart G.edge where
  L := L
  R := R
  li := by
    have h : ∀ i j, L i = L j → i = j := by decide +kernel
    exact fun {i j} => h i j
  ri := by
    have h : ∀ i j, R i = R j → i = j := by decide +kernel
    exact fun {i j} => h i j
  near := by unfold Patch.edge Neighbor; decide +kernel

def P : Perm Idx where
  toFun := ![0, 1, 3, 4, 6, 2, 7, 9, 5, 10, 12, 8, 14, 16, 11, 17, 13, 19, 15, 20, 22, 18, 23, 24, 21]
  invFun := ![0, 1, 5, 2, 3, 8, 4, 6, 11, 7, 9, 14, 10, 16, 12, 18, 13, 15, 21, 17, 19, 24, 20, 22, 23]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
def Q : Perm Idx where
  toFun := ![0, 2, 3, 5, 1, 6, 8, 4, 9, 11, 7, 12, 15, 10, 16, 18, 13, 14, 19, 21, 17, 22, 23, 20, 24]
  invFun := ![0, 4, 1, 2, 7, 3, 5, 10, 6, 8, 13, 9, 11, 16, 17, 12, 14, 20, 15, 18, 23, 19, 21, 22, 24]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
def region : Idx → Option (Fin 7) := ![none, some 0, none, some 1, some 0, some 0, some 2, some 1, some 1, some 3, some 2, some 2, some 4, some 3, some 3, some 5, none, some 4, some 4, some 6, some 5, some 5, none, some 6, some 6]

theorem lower : Sextets G.edge 7 := by
  refine ⟨P,Q,region,?_,?_,?_,?_,?_⟩
  · unfold Allowed Patch.edge; decide +kernel
  · unfold Allowed Patch.edge; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upper (n : ℕ) (s : Pack G.edge n) : n ≤ 7 := by
  have mirror : G.mirrored := by unfold Patch.mirrored; decide +kernel
  have bound := s.budget mirror 5 10 (by decide +kernel)
  have total : ∑ i, G.price i = 78 := by decide +kernel
  rw [total] at bound
  omega

theorem clar : Sextets G.edge 7 ∧ ∀ n, Sextets G.edge n → n ≤ 7 :=
  ⟨lower, fun n h => upper n h.pack⟩

theorem sharp : Capacity G.edge 7 := capacity chart lower.pack upper

assert_kernel_only clar
assert_kernel_only upper
assert_kernel_only sharp
end Patch50

end TetraStereo.Clar
