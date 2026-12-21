module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBloch

@[expose] public section

/-! # A weighted six-vector frame bound in three dimensions -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K]

/-- The sum of squares of the entries of a second moment matrix is at
least one third of the squared trace. The weights need not be uniform. -/
theorem welch (m : K → ℝ) (u : K → Dir) (h : ∑ k, m k * inner (u k) (u k) = 6) :
    12 ≤ ∑ k, ∑ l, m k * m l * inner (u k) (u l) ^ 2 := by
  let X := fun k => m k * (u k).x * (u k).x
  let Y := fun k => m k * (u k).y * (u k).y
  let Z := fun k => m k * (u k).z * (u k).z
  let A := fun k => m k * (u k).x * (u k).y
  let B := fun k => m k * (u k).x * (u k).z
  let C := fun k => m k * (u k).y * (u k).z
  have tr : (∑ k, X k) + (∑ k, Y k) + (∑ k, Z k) = 6 := by
    rw [←h,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    simp only [X,Y,Z,inner]
    ring
  have entry (k l : K) : m k * m l * inner (u k) (u l) ^ 2 =
      X k * X l + Y k * Y l + Z k * Z l +
      (A k * A l + B k * B l + C k * C l) +
      (A k * A l + B k * B l + C k * C l) := by
    simp only [X,Y,Z,A,B,C,inner]
    ring
  simp only [entry,sum_add_distrib,←mul_sum,←sum_mul]
  nlinarith [sq_nonneg ((∑ k, X k) - 2),sq_nonneg ((∑ k, Y k) - 2),
    sq_nonneg ((∑ k, Z k) - 2),sq_nonneg (∑ k, A k),
    sq_nonneg (∑ k, B k),sq_nonneg (∑ k, C k)]

def moment {Z : Type*} [Fintype Z] (F : Site → Z → Bra) (i j : Site) : ℝ :=
  ∑ u, ∑ v, weight (F i u) * weight (F j v) *
    inner (axis i (F i u)) (axis j (F j v)) ^ 2

theorem moment_total {Z : Type*} [Fintype Z] {F : Site → Z → Bra}
    (f : ∀ k, Frame (F k)) : 12 ≤ ∑ i, ∑ j, moment F i j := by
  let m (x : Site × Z) := weight (F x.1 x.2)
  let n (x : Site × Z) := axis x.1 (F x.1 x.2)
  have h : (∑ k, m k * inner (n k) (n k)) = 6 := by
    simp only [Fintype.sum_prod_type,m,n,axis_weighted,fun i => (f i).mass]
    simp
  apply (welch m n h).trans_eq
  simp only [Fintype.sum_prod_type,m,n,moment]
  exact sum_congr rfl fun i _ => sum_comm

theorem moment_le {Z : Type*} [Fintype Z] {F : Site → Z → Bra}
    (f : ∀ k, Frame (F k)) (i j : Site) : moment F i j ≤ 1 := by
  have e : (∑ u, ∑ v, weight (F i u) * weight (F j v)) = 1 := by
    simp only [←mul_sum,(f _).mass,mul_one]
  rw [←e]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  have a := axis_le i (F i u)
  have b := axis_le j (F j v)
  exact mul_le_of_le_one_right (mul_nonneg (weight_ge _) (weight_ge _))
    (by nlinarith [inner_upper a b,inner_lower a b])

assert_kernel_only moment_total

end
end TetraStereo.Clar.Affinity
