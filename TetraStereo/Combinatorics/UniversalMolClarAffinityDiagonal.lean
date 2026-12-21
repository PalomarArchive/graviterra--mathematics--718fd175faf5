module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTriple

@[expose] public section

/-! # Second moment control, with cancellation of the cubic on balanced frames -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

def diagonal (b adj : Bool) : ℝ := if b then 1 else 1 + |tilt adj|

theorem second_avg (f : ∀ l, Frame (F l)) (ij : i ≠ j) (b : Bool) :
    avg F b (fun z => radial F i j z * radial F i j z) =
      moment F i j + rate (adjacent i j) b * cube F i j := by
  unfold radial
  rw [avg_pair f ij b (fun u v => dot F i j u v * dot F i j u v)]
  simp only [moment,cube,mul_sum,←sum_add_distrib,dot]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

theorem cube_le (F : Site → Z → Bra) (i j : Site) : |cube F i j| ≤ moment F i j := by
  unfold cube moment
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro u _
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro v _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (weight_ge _) (weight_ge _)),abs_pow,pow_succ,sq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (dot_le F i j u v))
    (mul_nonneg (weight_ge _) (weight_ge _))

theorem star_diag (f : ∀ l, Frame (F l)) (ij : i ≠ j) (b : Bool)
    (bal : b = true → Balanced (F i)) :
    paired F (fun z => radial F i j z * radial F i j z) ≤
      2 * diagonal b (adjacent i j) * moment F i j := by
  have m : rate (adjacent i j) false + rate (adjacent i j) true = 2 * tilt (adjacent i j) := by
    cases adjacent i j <;> norm_num [tilt,rate]
  rw [paired,second_avg f ij,second_avg f ij]
  cases b
  · have h : tilt (adjacent i j) * cube F i j ≤ |tilt (adjacent i j)| * moment F i j := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (cube_le _ _ _) (abs_nonneg _)
    simp only [diagonal,Bool.false_eq_true,ite_false]
    linarith only [h,congrArg (· * cube F i j) m]
  rw [cube_zero (bal rfl)]
  simp only [diagonal,ite_true]
  linarith

assert_kernel_only star_diag

end
end TetraStereo.Clar.Affinity
