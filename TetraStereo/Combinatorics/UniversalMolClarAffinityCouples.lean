module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityAverage

@[expose] public section

/-! # Independent single sites and one Bell-pair outcome law -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

abbrev Pair := Site × Site
abbrev Twin (Z : Type*) := Z × Z

def single (F : Site → Z → Bra) (i : Site) (u : Z) := weight (F i u)
def plain (F : Site → Z → Bra) (p : Pair) (x : Twin Z) := single F p.1 x.1 * single F p.2 x.2
def chord (F : Site → Z → Bra) (p : Pair) (x : Twin Z) := dot F p.1 p.2 x.1 x.2
def coupled (F : Site → Z → Bra) (p : Pair) (x : Twin Z) := plain F p x * (1 + chord F p x)

omit [Fintype Z] in
theorem dot_swap (F : Site → Z → Bra) (i j : Site) (u v : Z) :
    dot F i j u v = dot F j i v u := by simp only [dot,inner]; ring

theorem moment_swap (F : Site → Z → Bra) (i j : Site) :
    moment F i j = moment F j i := by
  unfold moment
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [mul_comm (weight _),show inner _ _ = _ from dot_swap F i j v u]
  rfl

omit [Fintype Z] in
theorem plain_ge (F : Site → Z → Bra) (p : Pair) (x : Twin Z) : 0 ≤ plain F p x :=
  mul_nonneg (weight_ge _) (weight_ge _)

omit [Fintype Z] in
theorem chord_le (F : Site → Z → Bra) (p : Pair) (x : Twin Z) : chord F p x ≤ 1 :=
  (le_abs_self _).trans (dot_le F _ _ _ _)

theorem plain_duo (F : Site → Z → Bra) (i j : Site) (g : Twin Z → ℝ) :
    ex (plain F (i,j)) g = duo (single F i) (single F j) (fun u v => g (u,v)) := by
  simp only [ex,plain,Fintype.sum_prod_type,duo,mul_sum,mul_assoc]

theorem plain_sq (F : Site → Z → Bra) (p : Pair) :
    ex (plain F p) (fun x => chord F p x ^ 2) = moment F p.1 p.2 := by
  rw [ex,Fintype.sum_prod_type]
  rfl

theorem plain_cube (F : Site → Z → Bra) (p : Pair) :
    ex (plain F p) (fun x => chord F p x ^ 3) = cube F p.1 p.2 := by
  rw [ex,Fintype.sum_prod_type]
  rfl

theorem single_unit (f : ∀ i, Frame (F i)) (i : Site) : ∑ u, single F i u = 1 :=
  (f i).mass

theorem single_dot (f : ∀ i, Frame (F i)) (i j : Site) (u : Z) :
    ex (single F j) (fun v => dot F i j u v) = 0 := centroid f i j u

theorem plain_unit (f : ∀ i, Frame (F i)) (p : Pair) :
    ∑ x, plain F p x = 1 := by
  simp only [plain,Fintype.sum_prod_type,←mul_sum,single_unit f,mul_one]

theorem plain_dot (f : ∀ i, Frame (F i)) (p : Pair) :
    ex (plain F p) (chord F p) = 0 := by
  rw [plain_duo F p.1 p.2]
  simp only [duo,chord,single_dot f,ex_const (single_unit f _)]

assert_kernel_only plain_dot

end
end TetraStereo.Clar.Affinity.Cyclic
