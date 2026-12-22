module

public import TetraStereo.Engine.RingRotorSplitExitTwo
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The two atoms and the continuous part of the transition

The conditional survival function is the sum of contributions from the two
endpoint atoms and the length of the intervening interval above threshold.
Integration against a uniform first coordinate recovers the joint limit.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology Interval
namespace TetraStereo.Engine.RingSaddle.SplitExit

/-- Tail at y after a first exponent u. The middle term is the length of
the intersection of the open interval between atoms with the upper ray. -/
def transition (c u y : ℝ) :=
  (if y < u/c then (1-u)/c else 0) +
    max 0 ((1-(1-u)/c) - max (u/c) y) +
    (if y < 1-(1-u)/c then u/c else 0)

variable {c x y : ℝ}

theorem transition_branches (hc : 1 < c) (u y : ℝ) :
    transition c u y = if u ≤ c*y+1-c then 0 else
      if u ≤ c*y then 1-y+(2*u-1)/c else 1 := by
  have hp := zero_lt_one.trans hc
  have ha : y < u/c ↔ c*y < u := by rw [lt_div_iff₀ hp,mul_comm]
  have hb : y < 1-(1-u)/c ↔ c*y+1-c < u := by
    rw [lt_sub_comm,div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith
  have hab : u/c < 1-(1-u)/c := by
    rw [lt_sub_iff_add_lt]
    field_simp
    linarith
  unfold transition
  by_cases h : u ≤ c*y + 1 - c
  · rw [ite_eq_left h]
    have h₁ := not_lt.mpr (show u ≤ c*y by linarith)
    have h₂ := le_of_not_gt (mt hb.mp (not_lt.mpr h))
    rw [ite_eq_right (mt ha.mp h₁),ite_eq_right (not_lt.mpr h₂),
      max_eq_right (le_of_not_gt (mt ha.mp h₁)), max_eq_left (sub_nonpos.mpr h₂)]
    ring
  · rw [ite_eq_right h]
    have h₂ := hb.mpr (lt_of_not_ge h)
    rw [ite_eq_left h₂]
    split
    · rename_i hi
      rw [max_eq_left hi.le,max_eq_right (sub_nonneg.mpr hab.le),
        ite_eq_right (not_le.mpr (ha.mp hi))]
      field_simp
      ring
    · rename_i hi
      rw [max_eq_right (le_of_not_gt hi),max_eq_right (sub_nonneg.mpr h₂.le),
        ite_eq_left (le_of_not_gt (mt ha.mpr hi))]
      ring

private theorem affine_integral (c y a b : ℝ) :
    (∫ u in a..b, 1-y+(2*u-1)/c) =
      (1-y)*b + (b^2-b)/c - ((1-y)*a + (a^2-a)/c) := by
  let F := fun u : ℝ => (1-y)*u + (u^2-u)/c
  have hd (u : ℝ) : HasDerivAt F (1-y+(2*u-1)/c) u := by
    have h := ((hasDerivAt_id' u).const_mul (1-y)).add
      (((((hasDerivAt_id' u).pow 2).sub (hasDerivAt_id' u))).div_const c)
    convert h using 1
    norm_num
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

private theorem tail_arithmetic (hc : 1 < c) (hx : x ∈ Icc (0:ℝ) 1)
    (_hy : y ∈ Icc (0:ℝ) 1) :
    let a := max x (c*y+1-c)
    let b := max x (min 1 (c*y))
    0 + ((1-y)*b + (b^2-b)/c - ((1-y)*a + (a^2-a)/c)) + (1-b) = survival c x y := by
  have hp := zero_lt_one.trans hc
  dsimp only
  rw [branches hc]
  split
  · rw [max_eq_left (by linarith : c*y+1-c ≤ x),
      max_eq_left ((min_le_right 1 (c*y)).trans (by assumption : c*y ≤ x))]
    ring
  · rename_i h
    have h₁ : x ≤ min 1 (c*y) := le_min hx.2 (lt_of_not_ge h).le
    rw [max_eq_right h₁]
    split
    · rw [max_eq_right (by linarith : x ≤ c*y+1-c)]
      rcases le_total 1 (c*y) with ht | ht
      · rw [min_eq_left ht]
        field_simp
        ring
      · rw [min_eq_right ht]
        field_simp
        ring
    · rw [max_eq_left (by linarith : c*y+1-c ≤ x)]
      rcases le_total 1 (c*y) with ht | ht
      · rw [min_eq_left ht]
        field_simp
        ring
      · rw [min_eq_right ht]
        field_simp
        ring

theorem transition_integral (hc : 1 < c) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ u in x..1, transition c u y) = survival c x y := by
  let a := max x (c*y+1-c)
  let b := max x (min 1 (c*y))
  let f := fun u => transition c u y
  have hp := zero_lt_one.trans hc
  have h₀ : x ≤ a := le_max_left ..
  have h₁ : a ≤ b := max_le_max le_rfl (le_min
    (by nlinarith [hy.2]) (by linarith))
  have h₂ : b ≤ 1 := max_le hx.2 (min_le_left ..)
  have ha : EqOn f (fun _ => (0:ℝ)) (Ι x a) := by
    rw [uIoc_of_le h₀]
    intro u hu
    have hh := (le_max_iff.mp hu.2).resolve_left (not_le.mpr hu.1)
    exact (transition_branches hc u y).trans (ite_eq_left hh)
  have hb : EqOn f (fun u => 1-y+(2*u-1)/c) (Ι a b) := by
    rw [uIoc_of_le h₁]
    intro u hu
    have hh := (le_max_iff.mp hu.2).resolve_left (not_le.mpr (h₀.trans_lt hu.1))
    exact (transition_branches hc u y).trans (by
      rw [ite_eq_right (not_le.mpr ((le_max_right ..).trans_lt hu.1)),
        ite_eq_left (hh.trans (min_le_right ..))])
  have hd : EqOn f (fun _ => (1:ℝ)) (Ι b 1) := by
    rw [uIoc_of_le h₂]
    intro u hu
    have hh := (min_lt_iff.mp ((le_max_right ..).trans_lt hu.1)).resolve_left
      (not_lt.mpr hu.2)
    exact (transition_branches hc u y).trans (by
      rw [ite_eq_right (by linarith : ¬ u ≤ c*y+1-c),ite_eq_right (not_le.mpr hh)])
  have hia : IntervalIntegrable f volume x a :=
    (intervalIntegrable_congr ha).mpr intervalIntegrable_const
  have hib : IntervalIntegrable f volume a b :=
    (intervalIntegrable_congr hb).mpr (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hid : IntervalIntegrable f volume b 1 :=
    (intervalIntegrable_congr hd).mpr intervalIntegrable_const
  change (∫ u in x..1, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hia (hib.trans hid),
    ← intervalIntegral.integral_add_adjacent_intervals hib hid,
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ha hu),
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => hb hu),
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => hd hu),
    intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_zero,affine_integral,← add_assoc]
  exact tail_arithmetic hc hx hy

assert_kernel_only transition_integral
end TetraStereo.Engine.RingSaddle.SplitExit
