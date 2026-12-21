module

public import TetraStereo.Combinatorics.UniversalMolClarAffinitySpoke

@[expose] public section

/-! # Uniform overlap bounds from the centered five-arm measurement score -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem point_score {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (d y : ℝ) :
    2*d*(p*y-q*y) ≤ 4*d^2 * loss p q + (p+q)*y^2 := by
  have e : 4*d^2 * loss p q + (p+q)*y^2 - 2*d*(p*y-q*y) =
      (d * (Real.sqrt p - Real.sqrt q) - y * Real.sqrt p)^2 +
      (d * (Real.sqrt p - Real.sqrt q) - y * Real.sqrt q)^2 := by
    unfold loss
    linear_combination (norm := ring)
      (-2*d^2+2*d*y-y^2) * Real.sq_sqrt hp + (-2*d^2-2*d*y-y^2) * Real.sq_sqrt hq
  exact sub_nonneg.mp (e.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem contrast_score (f : ∀ l, Frame (F l)) (d : ℝ) (Y : (Site → Z) → ℝ) :
    2*d*(avg F false Y - avg F true Y) ≤
      4*d^2 * (1-overlap F) + paired F (fun z => Y z^2) := by
  rw [←all_loss f,paired_sum,avg,avg,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun _ _ => point_score (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) d _

/-- A strict gap for every finite rank-one qubit POVM. Balanced local
frames, including every projective setting, have a larger uniform gap. -/
def improved (b : Bool) : ℝ := if b then 114/115 else 139/140

theorem improved_pos (b) : 0 < improved b := by cases b <;> norm_num [improved]
theorem improved_lt (b) : improved b < 1 := by cases b <;> norm_num [improved]

theorem improved_gap (f : ∀ l, Frame (F l)) (b : Bool)
    (bal : b = true → ∀ i, Balanced (F i)) : overlap F ≤ improved b := by
  obtain ⟨i,u⟩ := good_center f
  have t := score_margin f b (fun e => bal e i) u
  have v := t.trans (contrast_score f (height b) (centeredScore F i))
  cases b <;> norm_num only [improved,height,cost,ite_true,ite_false,Bool.false_eq_true] at v ⊢ <;>
    linarith only [v]

assert_kernel_only improved_gap

end
end TetraStereo.Clar.Affinity
