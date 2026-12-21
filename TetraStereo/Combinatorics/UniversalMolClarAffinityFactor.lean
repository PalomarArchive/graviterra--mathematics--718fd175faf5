module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityCouples

@[expose] public section

/-! # Marginals and centered insertions on one matched edge -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem correction (F : Site → Z → Bra) (p : Pair) (g : Twin Z → ℝ) :
    ex (coupled F p) g =
      ex (plain F p) g + ex (plain F p) (fun x => chord F p x * g x) := by
  simp only [ex,coupled,mul_add,mul_one,add_mul,sum_add_distrib,mul_assoc]

theorem coupled_unit (f : ∀ i, Frame (F i)) (p : Pair) : ∑ x, coupled F p x = 1 := by
  simpa only [ex,mul_one,plain_unit f _] using
    (correction F p (fun _ => 1)).trans (by simp only [ex_const (plain_unit f _),mul_one,plain_dot f,
      add_zero] : _ = (1:ℝ))

theorem coupled_first (f : ∀ i, Frame (F i)) (i j : Site) (g : Z → ℝ) :
    ex (coupled F (i,j)) (fun x => g x.1) = ex (single F i) g := by
  rw [correction,plain_duo,plain_duo]
  simp only [duo,chord,ex_right,ex_const (single_unit f _),single_dot f,zero_mul,add_zero]

theorem ex_swap (F : Site → Z → Bra) (i j : Site) (g : Twin Z → ℝ) :
    ex (coupled F (i,j)) g = ex (coupled F (j,i)) (fun x => g x.swap) := by
  simp only [ex,coupled,plain,chord,Fintype.sum_prod_type,Prod.swap_prod_mk]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
    rw [dot_swap,mul_comm (single _ _ _)]

theorem coupled_last (f : ∀ i, Frame (F i)) (i j : Site) (g : Z → ℝ) :
    ex (coupled F (i,j)) (fun x => g x.2) = ex (single F j) g :=
  (ex_swap _ _ _ _).trans (coupled_first f j i g)

theorem coupled_chord (f : ∀ i, Frame (F i)) (p : Pair) :
    ex (coupled F p) (chord F p) = moment F p.1 p.2 := by
  rw [correction,plain_dot f,zero_add,←plain_sq F p]
  simp only [sq]

theorem coupled_square (F : Site → Z → Bra) (p : Pair) :
    ex (coupled F p) (fun x => chord F p x ^ 2) =
    moment F p.1 p.2 + cube F p.1 p.2 := by
  rw [correction,plain_sq,←plain_cube F p]
  simp only [pow_succ' _ 2]

theorem plain_factors (F : Site → Z → Bra) (i j : Site) (g h : Z → ℝ) :
    ex (plain F (i,j)) (fun x => g x.1 * h x.2) =
      ex (single F i) g * ex (single F j) h := by
  rw [plain_duo]
  simp only [duo,ex_left,ex_right]

theorem inserted (F : Site → Z → Bra) (i j : Site) (g h : Z → ℝ)
    (v : ex (single F j) h = 0) :
    ex (coupled F (i,j)) (fun x => g x.1 * h x.2) =
      ex (plain F (i,j)) (fun x => chord F (i,j) x * (g x.1 * h x.2)) := by
  rw [correction,plain_factors,v,mul_zero,zero_add]

assert_kernel_only inserted
assert_kernel_only coupled_square

end
end TetraStereo.Clar.Affinity.Cyclic
