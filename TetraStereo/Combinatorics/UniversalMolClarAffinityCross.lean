module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityDominance

@[expose] public section

/-! # The two multiplicative quadratures of a rectilinear cross amplitude -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

/-- Either real or purely imaginary, allowing zero. -/
def Straight (x : ℂ) := x.re = 0 ∨ x.im = 0

/-- When the two amplitudes are both visible, their modulus ratio is fixed. -/
structure Regular (r : ℝ) (x y : ℂ) : Prop where
  phase : Straight (conj x*y)
  ratio : x ≠ 0 → y ≠ 0 → ‖x‖ = r * ‖y‖

def quadrature (b : Bool) (x : ℂ) :=
  if b then |x.re| - |x.im| else |x.re| + |x.im|

theorem quadrature_self (b : Bool) (x : ℂ) : quadrature b (conj x*x) = ‖x‖^2 := by
  rw [←Complex.normSq_eq_conj_mul_self]
  rw [←Complex.normSq_eq_norm_sq]
  simp [quadrature,abs_of_nonneg (Complex.normSq_nonneg _)]

theorem quadrature_double (x : ℂ) :
    quadrature false x + quadrature true x = 2 * |x.re| := by
  simp [quadrature]
  ring

variable {x y u v : ℂ} {r s : ℝ}

theorem Straight.mul (h : Straight x) (e : Straight y) : Straight (x*y) := by
  rcases h with h|h <;> rcases e with e|e <;> simp [Straight,h,e]

theorem Straight.quadrature_mul (b : Bool) (h : Straight x) (e : Straight y) :
    quadrature b (x*y) = quadrature b x * quadrature b y := by
  rcases h with h|h <;> rcases e with e|e <;> cases b <;>
    simp [quadrature,h,e,abs_mul,mul_comm]

theorem Regular.product (h : Regular r x y) (e : Regular s u v) :
    Regular (r*s) (x*u) (y*v) := by
  constructor
  · rw [map_mul,mul_mul_mul_comm]
    exact h.phase.mul e.phase
  intro a b
  rw [norm_mul,norm_mul,h.ratio (left_ne_zero_of_mul a) (left_ne_zero_of_mul b),
    e.ratio (right_ne_zero_of_mul a) (right_ne_zero_of_mul b)]
  ring

theorem Regular.self (x : ℂ) : Regular 1 x x := by
  constructor
  · rw [←Complex.normSq_eq_conj_mul_self]
    exact .inr rfl
  simp

theorem Regular.prod {K : Type*} (S : Finset K) {a : K → ℝ} {f g : K → ℂ}
    (h : ∀ i, Regular (a i) (f i) (g i)) :
    Regular (∏ i ∈ S, a i) (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  induction S using Finset.induction with
  | empty => simpa using Regular.self 1
  | @insert i S n ih =>
    rw [prod_insert n,prod_insert n,prod_insert n]
    exact (h i).product ih

theorem Straight.quadrature_prod {K : Type*} (S : Finset K) (b : Bool) {f : K → ℂ}
    (h : ∀ i, Straight (f i)) : quadrature b (∏ i ∈ S, f i) =
      ∏ i ∈ S, quadrature b (f i) := by
  have help (T : Finset K) : Straight (∏ i ∈ T, f i) := by
    induction T using Finset.induction with
    | empty => simp [Straight]
    | @insert i T n ih => rw [prod_insert n]; exact (h i).mul ih
  induction S using Finset.induction with
  | empty => simp [quadrature]
  | @insert i S n ih =>
    rw [prod_insert n,prod_insert n,Straight.quadrature_mul b (h i) (help S),ih]

assert_kernel_only Regular.prod
assert_kernel_only Straight.quadrature_prod

end
end TetraStereo.Clar.Affinity
