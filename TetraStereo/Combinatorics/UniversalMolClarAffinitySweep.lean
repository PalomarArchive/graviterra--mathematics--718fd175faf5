module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityRectangle

@[expose] public section

/-! # The four cross-bond entries of a path -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def grid (F : Site → Z → Bra) (i j k l : Site) :=
  duo (coupled F (i,j)) (coupled F (k,l))

theorem grid_left (F : Site → Z → Bra) (i j k l : Site) (g : Twin Z → Twin Z → ℝ) :
    grid F i j k l g = grid F j i k l (fun x y => g x.swap y) :=
  ex_swap _ _ _ _

theorem grid_right (F : Site → Z → Bra) (i j k l : Site) (g : Twin Z → Twin Z → ℝ) :
    grid F i j k l g = grid F i j l k (fun x y => g x y.swap) := by
  simp only [grid,duo,ex_swap F k l]

theorem grid_swap (F : Site → Z → Bra) (i j k l : Site) (g : Twin Z → Twin Z → ℝ) :
    grid F i j k l g = grid F k l i j (fun y x => g x y) :=
  duo_comm _ _ _

theorem square_ac (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F i k x.1 y.1 ^ 2) = moment F i k := by
  simp only [grid,duo]
  have g (x : Twin Z) : ex (coupled F (k,l)) (fun y => dot F i k x.1 y.1 ^ 2) =
      profile F i k x.1 := coupled_first f k l (fun u => dot F i k x.1 u ^ 2)
  simp only [g,coupled_first f,profile_moment]

theorem square_bc (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F j k x.2 y.1 ^ 2) = moment F j k :=
  (grid_left _ _ _ _ _ _).trans (square_ac f j i k l)

theorem square_ad (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F i l x.1 y.2 ^ 2) = moment F i l :=
  (grid_right _ _ _ _ _ _).trans (square_ac f i j l k)

theorem square_bd (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F j l x.2 y.2 ^ 2) = moment F j l :=
  (grid_right _ _ _ _ _ _).trans (square_bc f i j l k)

theorem ac_ad (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F i k x.1 y.1 * dot F i l x.1 y.2) ≤
      Real.sqrt (moment F k l) * (Real.sqrt (moment F i k) * Real.sqrt (moment F i l)) := by
  let h (u : Z) := ex (coupled F (k,l)) (fun y => dot F i k u y.1 * dot F i l u y.2)
  change ex (coupled F (i,j)) (fun x => h x.1) ≤ _
  rw [coupled_first f]
  exact triangle_bound f i k l

theorem bc_bd (f : ∀ i, Frame (F i)) (i j k l : Site) :
    grid F i j k l (fun x y => dot F j k x.2 y.1 * dot F j l x.2 y.2) ≤
      Real.sqrt (moment F k l) * (Real.sqrt (moment F j k) * Real.sqrt (moment F j l)) :=
  (grid_left _ _ _ _ _ _).trans_le (ac_ad f j i k l)

assert_kernel_only bc_bd

end
end TetraStereo.Clar.Affinity.Cyclic
