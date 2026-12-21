module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityResidual

@[expose] public section

/-! # Bounding the six-site score on one matching -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem strip_residual (f : ∀ i, Frame (F i)) (i j k l : Site) :
    Residual (coupled F (i,j)) (coupled F (k,l)) (strip F i j k l) := by
  constructor
  · intro x
    unfold strip
    simp only [div_eq_mul_inv,ex_add,ex_right,coupled_first f,coupled_last f,single_dot f,
      add_zero,zero_mul]
  intro y
  unfold strip
  simp only [dot_swap F i k,dot_swap F j k,dot_swap F i l,dot_swap F j l,div_eq_mul_inv,
    ex_add,ex_right,coupled_first f,coupled_last f,single_dot f,add_zero,zero_mul]

def paths (F : Site → Z → Bra) (p q r : Pair) :=
  joinedScore (chord F p) (chord F q) (chord F r)
    (strip F p.1 p.2 q.1 q.2) (strip F q.1 q.2 r.1 r.2) (strip F r.1 r.2 p.1 p.2)

def side (F : Site → Z → Bra) (p q r : Pair) :=
  moment F p.1 p.2 + moment F q.1 q.2 + moment F r.1 r.2

def skew (F : Site → Z → Bra) (p q r : Pair) :=
  cube F p.1 p.2 + cube F q.1 q.2 + cube F r.1 r.2

def cycleCost (F : Site → Z → Bra) (c d : ℝ) (p q r : Pair) :=
  side F p q r + skew F p q r + 2/3*(side F p q r)^2 +
    stripCost F c d p.1 p.2 q.1 q.2 + stripCost F c d q.1 q.2 r.1 r.2 +
    stripCost F c d r.1 r.2 p.1 p.2

theorem triple_square (a b c : ℝ) :
    2*(a*b+b*c+c*a) ≤ 2/3*(a+b+c)^2 := by
  linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

theorem cycle_bound (f : ∀ i, Frame (F i)) {c d : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) (t : 8*c*d = 3) (p q r : Pair) :
    trio (coupled F p) (coupled F q) (coupled F r) (fun x y z => paths F p q r x y z ^ 2)
      ≤ cycleCost F c d p q r := by
  have u := trio_square (coupled_unit f p) (coupled_unit f q) (coupled_unit f r)
    (chord F p) (chord F q) (chord F r)
    (strip_residual f p.1 p.2 q.1 q.2) (strip_residual f q.1 q.2 r.1 r.2)
    (strip_residual f r.1 r.2 p.1 p.2)
  simp only [coupled_square,coupled_chord f] at u
  apply u.trans_le
  have w (a b : Pair) := strip_bound f hc hd t a.1 a.2 b.1 b.2
  unfold grid at w
  unfold cycleCost side skew
  linarith only [w p q,w q r,w r p,
    triple_square (moment F p.1 p.2) (moment F q.1 q.2) (moment F r.1 r.2)]

assert_kernel_only cycle_bound

end
end TetraStereo.Clar.Affinity.Cyclic
