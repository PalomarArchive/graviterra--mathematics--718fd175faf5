module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityMiss

@[expose] public section

/-! # An explicit affinity bound for all Pauli settings -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

def xyzBase : ℝ := (7 + Real.sqrt 65) / Real.sqrt 240

theorem xyz_floor : 217/225 ≤ xyzBase := by
  unfold xyzBase
  rw [le_div_iff₀ (by positivity)]
  have a : Real.sqrt 240 ≤ 31/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 240)]
  have b : 8 ≤ Real.sqrt 65 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 65),Real.sqrt_nonneg 65]
  linarith

theorem xyz_top : xyzBase < 1 := by
  unfold xyzBase
  rw [div_lt_iff₀ (by positivity),one_mul]
  have a : 61/4 ≤ Real.sqrt 240 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 240),Real.sqrt_nonneg 240]
  have b : Real.sqrt 65 < 33/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 65)]
  linarith

theorem split_cs (F : Site → Bool → Bra) (S : Finset (Site → Bool)) :
    (∑ z ∈ S, ‖block F false z‖ * ‖block F true z‖)^2 ≤
      (∑ z ∈ S, law F false z) * ∑ z ∈ S, law F true z := by
  simp only [law,Complex.normSq_eq_norm_sq]
  exact sum_mul_sq_le_sq_mul_sq S _ _

theorem exceptional (p : Palette F C) (s : Bool) (a : hits C s = 3)
    (b : hits C (!s) = 0) : overlap F ≤ xyzBase := by
  have l := split_cs F (misses F s)
  have r := split_cs F (misses F s)ᶜ
  rw [missed p s a b,missed p s a b] at l
  rw [hit p s a b,hit p s a b] at r
  rw [overlap,←sum_add_sum_compl (misses F s),xyzBase,add_div]
  apply add_le_add
  · refine le_of_sq_le_sq (l.trans_eq ?_) (by positivity)
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 240)]
    norm_num [den]
  refine le_of_sq_le_sq (r.trans_eq ?_) (by positivity)
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 65),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 240)]
  norm_num [den]

theorem xyz (p : Palette F C) : overlap F ≤ xyzBase := by
  rcases either_pattern C with ⟨i,j,ne,u,e⟩|⟨s,a,b⟩
  · have m := pair_loss p.frame ne true (fun _ => p.balanced i)
    rw [moment_color p e,u] at m
    apply le_trans _ xyz_floor
    norm_num [factor] at m
    linarith
  exact exceptional p s a b

assert_kernel_only xyz

end
end TetraStereo.Clar.Affinity
