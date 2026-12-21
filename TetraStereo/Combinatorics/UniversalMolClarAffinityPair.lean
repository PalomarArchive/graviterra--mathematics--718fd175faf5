module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityContrast
public import TetraStereo.Combinatorics.UniversalMolClarAffinityWelch

@[expose] public section

/-! # The off-diagonal frame moments constrain the total overlap -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j : Site}

def cube (F : Site → Z → Bra) (i j : Site) : ℝ :=
  ∑ u, ∑ v, weight (F i u) * weight (F j v) *
    inner (axis i (F i u)) (axis j (F j v)) ^ 3

theorem cube_zero (a : Balanced (F i)) (j : Site) : cube F i j = 0 := by
  unfold cube
  rw [sum_comm]
  apply sum_eq_zero
  intro v _
  have e := axis_balance a i (axis j (F j v))
  rw [←mul_zero (weight (F j v)),←e,mul_sum]
  exact sum_congr rfl fun u _ => by ring

theorem pair_loss (f : ∀ k, Frame (F k)) (h : i ≠ j) (b : Bool)
    (bal : b = true → Balanced (F i)) :
    moment F i j ≤ factor b (adjacent i j) * (1-overlap F) := by
  have z : slope b (adjacent i j) * cube F i j = 0 := by
    cases b
    · simp [slope]
    rw [cube_zero (bal rfl),mul_zero]
  have n (b : Bool) (u v : Z) : 0 ≤ pairMass F b i j u v :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (marginal_loss f i j) (factor_ge _ _))
  rw [←sub_zero (moment _ _ _),←z]
  simp only [cube,moment,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  have a := axis_le i (F i u)
  have d := axis_le j (F j v)
  exact uniform_contrast _ _ (n _ u v) (n _ u v) (mul_nonneg (weight_ge _) (weight_ge _))
    (inner_lower a d) (inner_upper a d) (pairMass_eq f h u v _) (pairMass_eq f h u v _)

theorem row_loss (f : ∀ k, Frame (F k)) (i : Site) (b : Bool)
    (bal : b = true → Balanced (F i)) :
    (∑ j, moment F i j) ≤ 1 + (2 * factor b true + 3 * factor b false) * (1-overlap F) := by
  let D := 1 - overlap F
  let a := factor b true
  let c := factor b false
  let line (j : Site) := (if j = i then (1:ℝ) - c * D else 0) +
    (↑(if adjacent i j then 1 else 0 : ℕ) : ℝ) * ((a - c) * D) + c * D
  have le (j : Site) : moment F i j ≤ line j := by
    by_cases p : j = i
    · subst j
      apply (moment_le f i i).trans_eq
      simp [line,no_loop]
    apply (pair_loss f (Ne.symm p) b bal).trans_eq
    cases e : adjacent i j <;> simp [line,p,e,a,c,D]
    ring
  apply (sum_le_sum fun j _ => le j).trans_eq
  simp only [line,sum_add_distrib,←sum_mul,←Nat.cast_sum,valence]
  simp [a,c,D]
  ring

assert_kernel_only pair_loss

end
end TetraStereo.Clar.Affinity
