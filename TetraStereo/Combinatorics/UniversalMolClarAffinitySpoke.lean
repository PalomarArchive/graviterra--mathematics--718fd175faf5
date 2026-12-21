module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityArms

@[expose] public section

/-! # Welch selects a center with a certified signal-to-noise ratio -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

theorem good_center (f : ∀ l, Frame (F l)) :
    ∃ i, 1 ≤ ∑ j ∈ spokes i, moment F i j := by
  by_contra! h
  have e (i) : (∑ j, moment F i j) < 2 := by
    have u := h i
    rw [spokes,sum_erase_eq_sub (mem_univ i)] at u
    linarith only [u,moment_le f i i]
  have v := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => e i)
  rw [sum_const,card_univ,site_card,nsmul_eq_mul] at v
  norm_num only at v
  linarith only [v,moment_total f]

def reserve (b : Bool) := 18 + 2 * overhead b + 4 * height b ^ 2 / cost b

theorem reserve_ge (b) : 0 ≤ reserve b := by
  cases b <;> norm_num [reserve,overhead,remainder,height,cost]

theorem spoke_margin (F : Site → Z → Bra) (b : Bool) (i j : Site) :
    2 * (ceilingMoment b (adjacent i j) * moment F i j) + reserve b * moment F i j ≤
      2 * height b * ((arm (adjacent i j) * rate (adjacent i j) false * moment F i j) -
        (arm (adjacent i j) * rate (adjacent i j) true * moment F i j)) +
      6 * ((arm (adjacent i j) * rate (adjacent i j) false * moment F i j) +
        (arm (adjacent i j) * rate (adjacent i j) true * moment F i j)) := by
  have m := mul_le_mul_of_nonneg_right (margin b (adjacent i j)) (moment_ge F i j)
  unfold reserve
  cases e : adjacent i j <;> rw [e] at m <;> norm_num [rate,tilt] at m ⊢ <;> linarith only [m]

theorem score_margin (f : ∀ l, Frame (F l)) (b : Bool)
    (bal : b = true → Balanced (F i)) (good : 1 ≤ ∑ j ∈ spokes i, moment F i j) :
    paired F (fun z => centeredScore F i z ^ 2) + 4 * height b ^ 2 / cost b ≤
      2 * height b * (avg F false (centeredScore F i) - avg F true (centeredScore F i)) := by
  have h := sum_le_sum (s := spokes i) fun j _ => spoke_margin F b i j
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at h
  rw [←avg_spoke f i false,←avg_spoke f i true] at h
  have u := mul_le_mul_of_nonneg_left good (reserve_ge b)
  rw [mul_one] at u
  rw [center_square f,center_mean f,center_mean f]
  have v := bound_spoke f i b bal
  unfold reserve at h u
  unfold paired at v ⊢
  linarith only [h,u,v]

assert_kernel_only score_margin

end
end TetraStereo.Clar.Affinity
