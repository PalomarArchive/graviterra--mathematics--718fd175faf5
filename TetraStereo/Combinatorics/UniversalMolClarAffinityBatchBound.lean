module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchDeficit

@[expose] public section

/-! # Uniform affinity deficit against arbitrary two-round feedback -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {r : Plan Site Z}

/-- A positive constant strictly below one, independent of the
measurement directions, feedback rule and number of outcomes. -/
def threshold := max (1/2) (1 - (uniform_defect.choose / ceiling) ^ 2 / 8)

theorem threshold_pos : 0 < threshold := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)

theorem threshold_lt : threshold < 1 := by
  have h := div_pos uniform_defect.choose_spec.1 ceiling_pos
  exact max_lt (by norm_num) (sub_lt_self _ (div_pos (pow_pos h 2) (by norm_num)))

theorem Plan.Valid.bound (h : r.Valid) : affinity r ≤ threshold := by
  have p := div_pos uniform_defect.choose_spec.1 ceiling_pos
  have e : uniform_defect.choose / ceiling ≤ delta r := by
    rw [div_le_iff₀ ceiling_pos,mul_comm]
    exact h.gap uniform_defect.choose_spec.2
  have t := (pow_le_pow_left₀ p.le e 2).trans h.delta_sq
  exact le_max_of_le_right (by linarith only [t])

def front (pad : Z) (A : Site → Bool) (F : Site → Z → Bra) (y : Site → Z) :=
  ∑ z ∈ segment pad A y, ‖block F false z‖ * ‖block F true z‖

theorem front_ge (pad : Z) (A : Site → Bool) (F : Site → Z → Bra) (y) : 0 ≤ front pad A F y :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem Plan.Valid.front_bound (h : r.Valid) :
    ∑ y, front r.pad r.early (r.next y) y ≤ threshold := by
  apply le_trans _ h.bound
  exact (r.reports (fun F z => ‖block F false z‖ * ‖block F true z‖)).symm.le

assert_kernel_only threshold_pos
assert_kernel_only threshold_lt
assert_kernel_only Plan.Valid.bound
assert_kernel_only Plan.Valid.front_bound

end
end TetraStereo.Clar.Affinity.Batch
