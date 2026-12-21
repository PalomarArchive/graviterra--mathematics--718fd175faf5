module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTriangle

@[expose] public section

/-! # The four-site cross term factors through two independent pair laws -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem ex_square_bound {p : Twin Z → ℝ} (n : ∀ a, 0 ≤ p a) (g h : Twin Z → ℝ) :
    ex p (fun a => g a * h a) ^ 2 ≤
    ex p (fun a => g a ^ 2) * ex p (fun a => h a ^ 2) := by
  have t := sum_mul_sq_le_sq_mul_sq univ (fun a => Real.sqrt (p a) * g a)
    (fun a => Real.sqrt (p a) * h a)
  have e (a) : Real.sqrt (p a) * g a * (Real.sqrt (p a) * h a) = p a * (g a * h a) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (n a)]
  simpa only [ex,e,mul_pow,Real.sq_sqrt (n _)] using t

def disjoint (F : Site → Z → Bra) (i j k l : Site) (x : Twin Z) :=
  ex (coupled F (k,l)) (fun y => dot F i k x.1 y.1 * dot F j l x.2 y.2)

theorem disjoint_square (f : ∀ i, Frame (F i)) (i j k l : Site) (x : Twin Z) :
    disjoint F i j k l x ^ 2 ≤
      moment F k l * (profile F i k x.1 * profile F j l x.2) := by
  rw [disjoint,inserted F k l _ _ (single_dot f j l x.2)]
  apply (ex_square_bound (plain_ge F (k,l)) _ _).trans_eq
  simp only [mul_pow,plain_sq]
  rw [plain_factors F k l (fun v => dot F i k x.1 v ^ 2) (fun w => dot F j l x.2 w ^ 2)]
  rfl

theorem disjoint_zero (f : ∀ i, Frame (F i)) (i j k l : Site) :
    ex (plain F (i,j)) (disjoint F i j k l) = 0 := by
  let g (x y : Twin Z) := dot F i k x.1 y.1 * dot F j l x.2 y.2
  change duo (plain F (i,j)) (coupled F (k,l)) g = 0
  rw [duo_comm]
  have u (y : Twin Z) : ex (plain F (i,j)) (fun x => g x y) = 0 := by
    simp only [g,dot_swap F i k,dot_swap F j l]
    rw [plain_factors F i j (dot F k i y.1) (dot F l j y.2),single_dot f,zero_mul]
  simp only [duo,u,ex_const (coupled_unit f _)]

theorem rectangle (f : ∀ i, Frame (F i)) (i j k l : Site) :
    duo (coupled F (i,j)) (coupled F (k,l))
      (fun x y => dot F i k x.1 y.1 * dot F j l x.2 y.2) ≤
      Real.sqrt (moment F i j) * (Real.sqrt (moment F k l) *
        (Real.sqrt (moment F i k) * Real.sqrt (moment F j l))) := by
  change ex (coupled F (i,j)) (disjoint F i j k l) ≤ _
  rw [correction,disjoint_zero f,zero_add]
  apply (ex_cs (plain_ge F (i,j)) _ _).trans
  rw [plain_sq]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := ex_mono (plain_ge F (i,j)) (disjoint_square f i j k l)
  rw [ex_left,plain_factors F i j (profile F i k) (profile F j l),
    profile_moment,profile_moment] at h
  apply (Real.sqrt_le_sqrt h).trans_eq
  rw [Real.sqrt_mul (moment_ge F k l),Real.sqrt_mul (moment_ge F i k)]

assert_kernel_only rectangle

end
end TetraStereo.Clar.Affinity.Cyclic
