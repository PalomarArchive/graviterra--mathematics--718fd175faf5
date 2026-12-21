module

public import TetraStereo.Combinatorics.UniversalMolClarAffinitySweep

@[expose] public section

/-! # One opposite pair and two neighboring pairs in the path score -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

omit [Fintype Z] in
theorem coupled_ge (F : Site → Z → Bra) (p : Pair) (x : Twin Z) : 0 ≤ coupled F p x := by
  have e : -1 ≤ chord F p x := (abs_le.mp (dot_le F _ _ _ _)).1
  exact mul_nonneg (plain_ge _ _ _) (by linarith)

theorem grid_mono (F : Site → Z → Bra) (i j k l : Site) {g h : Twin Z → Twin Z → ℝ}
    (u : ∀ x y, g x y ≤ h x y) : grid F i j k l g ≤ grid F i j k l h :=
  ex_mono (coupled_ge _ _) fun x => ex_mono (coupled_ge _ _) (u x)

theorem grid_add (F : Site → Z → Bra) (i j k l : Site) (g h : Twin Z → Twin Z → ℝ) :
    grid F i j k l (fun x y => g x y + h x y) = grid F i j k l g + grid F i j k l h := by
  simp only [grid,duo,ex_add]

theorem grid_left_mul (F : Site → Z → Bra) (i j k l : Site)
    (c : ℝ) (g : Twin Z → Twin Z → ℝ) :
    grid F i j k l (fun x y => c * g x y) = c * grid F i j k l g := by
  simp only [grid,duo,ex_left]

theorem ac_bc (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F i k x.1 y.1 * dot F j k x.2 y.1) ≤
      Real.sqrt (moment F i j) * (Real.sqrt (moment F i k) * Real.sqrt (moment F j k)) := by
  rw [grid_swap]
  simp only [dot_swap F i k,dot_swap F j k,moment_swap F i k,moment_swap F j k]
  exact ac_ad f k l i j

theorem ad_bc (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F i l x.1 y.2 * dot F j k x.2 y.1) ≤
      Real.sqrt (moment F i j) * (Real.sqrt (moment F k l) *
        (Real.sqrt (moment F i l) * Real.sqrt (moment F j k))) := by
  rw [grid_right,moment_swap F k l]
  exact rectangle f i j l k

theorem score_decompose (x y z w : ℝ) :
    (x + (y+z+w)/2)^2 ≤
      x^2 + 3/4*(y^2 + z^2 + w^2) + y*x + x*z + w*x := by
  linarith only [sq_nonneg (y-z),sq_nonneg (z-w),sq_nonneg (w-y)]

assert_kernel_only ac_bc
assert_kernel_only ad_bc

end
end TetraStereo.Clar.Affinity.Cyclic
