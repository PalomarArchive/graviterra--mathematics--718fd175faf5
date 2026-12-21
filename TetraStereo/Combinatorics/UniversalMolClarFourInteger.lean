module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueDouble
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # An exact four by four determinant over the Gaussian integers

The data representation uses pairs of integers. The certificate
expands by the first row and transports the result to the usual
complex determinant.
-/
namespace TetraStereo.Clar.Four
open Matrix
open scoped ComplexConjugate

abbrev G := ℤ × ℤ
def gm (x y : G) : G := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def gs (z : G) : G := (z.1,-z.2)
def embed (x : G) : ℂ := ⟨x.1,x.2⟩

theorem add (x y : G) : embed (x+y) = embed x + embed y := by
  apply Complex.ext <;> simp [embed]
theorem sub (x y : G) : embed (x-y) = embed x - embed y := by
  apply Complex.ext <;> simp [embed]
theorem mul (x y : G) : embed (gm x y) = embed x * embed y := by
  apply Complex.ext <;> simp [embed,gm]
theorem adj (x : G) : embed (gs x) = conj (embed x) := by
  apply Complex.ext <;> simp [embed,gs]
theorem nz {x : G} (h : x ≠ 0) : embed x ≠ 0 := by
  intro f
  apply h
  exact Prod.ext (by simpa [embed] using congrArg Complex.re f)
    (by simpa [embed] using congrArg Complex.im f)

abbrev Box := Fin 4 → Fin 4 → G
def d3 (A : Fin 3 → Fin 3 → G) :=
  let t := fun (i j k : Fin 3) => gm (gm (A 0 i) (A 1 j)) (A 2 k)
  t 0 1 2 - t 0 2 1 - t 1 0 2 + t 1 2 0 + t 2 0 1 - t 2 1 0
def co (A : Box) (j : Fin 4) :=
  gm (A 0 j) (d3 fun a b => A a.succ (j.succAbove b))
def determinant (A : Box) := co A 0 - co A 1 + co A 2 - co A 3

theorem exact_det (A : Box) :
    (Matrix.of fun i j => embed (A i j)).det = embed (determinant A) := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three,submatrix_apply,of_apply,determinant,co,d3,sub,add,mul]
  norm_num
  ring

theorem invert (A : Box) (ok : determinant A ≠ 0) (x : Fin 4 → ℂ)
    (z : ∀ i, ∑ j, embed (A i j) * x j = 0) : x = 0 := by
  let M := Matrix.of fun i j => embed (A i j)
  have t : IsUnit M := (isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr ((exact_det A).symm ▸ nz ok))
  apply Matrix.mulVec_injective_of_isUnit t
  rw [mulVec_zero]
  exact funext z

assert_kernel_only exact_det
assert_kernel_only invert
end TetraStereo.Clar.Four
