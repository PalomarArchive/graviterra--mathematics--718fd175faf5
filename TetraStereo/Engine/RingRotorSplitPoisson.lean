module

public import TetraStereo.Engine.RingRotorSplitClockTurns
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Regeneration at a deterministic range ratio

Start with the decreasing turns of a uniform restart clock of range C.
Stop at the first turn at or below t C and retain this turn. The count
above the cutoff has Poisson mass at log(1/t). After division by t the
entire retained sequence has the original law independently of the count.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Clock

namespace Turns
abbrev Path := ℕ → ℝ

/-- The mass in ratio coordinates. -/
def mass (t : ℝ) (n : ℕ) := t * Real.log (1/t)^n / (n.factorial : ℝ)

/-- The first n turns exceed the level and the next turn does not. -/
def block (C t : ℝ) (n : ℕ) : Set Path :=
  {x | (∀ i < n, t*C < x i) ∧ x n ≤ t*C}

def after (t : ℝ) (n : ℕ) (x : Path) : Path := fun i => x (n+i)/t

def joint (C t : ℝ) (n : ℕ) (U : Set Path) := block C t n ∩ (after t n ⁻¹' U)

variable {C t u : ℝ} {n : ℕ} {U : Set Path}

theorem block_meas (C t : ℝ) (n : ℕ) : MeasurableSet (block C t n) := by
  have he : block C t n = (⋂ i, ⋂ (_ : i < n), {x : Path | t*C < x i}) ∩
      {x : Path | x n ≤ t*C} := by ext x; simp [block]
  rw [he]
  exact (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    measurableSet_lt measurable_const (measurable_pi_apply i)))).inter
      (measurableSet_le (measurable_pi_apply n) measurable_const)

@[fun_prop] theorem after_meas (t : ℝ) (n : ℕ) : Measurable (after t n) :=
  by unfold after; fun_prop

theorem joint_meas (C t : ℝ) (n : ℕ) (hU : MeasurableSet U) :
    MeasurableSet (joint C t n U) :=
  (block_meas C t n).inter (hU.preimage (after_meas t n))

theorem mass_step (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ) :
    (∫ u in Ioc t 1, mass (t/u) n) = mass t (n+1) := by
  let F := fun u : ℝ => t * Real.log (u/t)^(n+1) / ((n+1).factorial : ℝ)
  have hd : ∀ u ∈ Set.uIcc t 1, HasDerivAt F (mass (t/u) n) u := by
    intro u hu
    rw [Set.uIcc_of_le ht'] at hu
    have hp := ht.trans_le hu.1
    have h := (((((hasDerivAt_id' u).div_const t).log
      (div_pos hp ht).ne').pow (n+1)).const_mul t).div_const ((n+1).factorial : ℝ)
    convert h using 1
    simp only [mass,one_div,inv_div,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel]
    field_simp
  have hi : IntervalIntegrable (fun u => mass (t/u) n) volume t 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht']
    have hne : ∀ u ∈ Icc t 1, u ≠ 0 := fun u hu => (ht.trans_le hu.1).ne'
    have hn : ∀ u ∈ Icc t 1, t/u ≠ 0 := fun u hu => div_ne_zero ht.ne' (hne u hu)
    have hr : ∀ u ∈ Icc t 1, 1/(t/u) ≠ 0 := fun u hu => div_ne_zero one_ne_zero (hn u hu)
    unfold mass
    fun_prop (disch := assumption)
  rw [← intervalIntegral.integral_of_le ht',
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) hd hi]
  simp [F,mass,div_self ht.ne']

variable {Ω : Type*} {r : Ω → Path}

theorem joint_zero (hc : 0 < C) (r : Ω → Path) (U : Set Path) (t u : ℝ) (ω : Ω) :
    grow C r (u,ω) ∈ joint C t 0 U ↔ u ≤ t ∧ grow C r (u/t,ω) ∈ U := by
  have he : after t 0 (grow C r (u,ω)) = grow C r (u/t,ω) := by
    funext i
    simp only [after,Nat.zero_add,grow]
    ring
  simp [joint,block,he,grow,prepend,mul_le_mul_iff_left₀ hc]

theorem joint_succ (hc : 0 < C) (hu : 0 < u) (r : Ω → Path) (U : Set Path)
    (t : ℝ) (n : ℕ) (ω : Ω) :
    grow C r (u,ω) ∈ joint C t (n+1) U ↔ t < u ∧ r ω ∈ joint C (t/u) n U := by
  have he : after t (n+1) (grow C r (u,ω)) = after (t/u) n (r ω) := by
    funext i
    simp only [after,Nat.succ_add,grow,prepend,div_div_eq_mul_div]
    ring
  have hh (y : ℝ) : t*C < u*y ↔ t/u*C < y := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hu,mul_comm y]
  have hl (y : ℝ) : u*y ≤ t*C ↔ y ≤ t/u*C := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu,mul_comm y]
  simp only [joint,mem_inter_iff,mem_preimage,he,block,mem_ofPred_eq]
  rw [Nat.forall_lt_succ_left']
  simp only [grow,prepend,hh,hl,mul_lt_iff_lt_one_left hc,div_lt_one hu]
  tauto

end Turns

open Turns
namespace Restart
variable {Ω : Type*} {G : MeasurableSpace Ω} [MeasurableSpace Ω]
  {μ : Measure Ω} {r : Ω → Path} {C t : ℝ} [IsProbabilityMeasure μ]

theorem slice (h : Restart μ G C r) {U : Set Path} (hU : MeasurableSet U) :
    μ.real (r ⁻¹' U) = ∫ u in Ioc (0:ℝ) 1, μ.real {ω | grow C r (u,ω) ∈ U} := by
  let f := U.indicator (1 : Path → ℝ)
  have hf : Measurable f := measurable_one.indicator hU
  have hi : Integrable (fun p => f (grow C r p)) (restartMeasure μ) := by
    unfold restartMeasure
    exact (integrable_const (1:ℝ)).indicator (hU.preimage h.image) |>.congr
      (Eventually.of_forall fun p => by by_cases h' : grow C r p ∈ U <;> simp [f,h'])
  rw [← integral_indicator_one (hU.preimage h.orig)]
  have he : (r ⁻¹' U).indicator (1 : Ω → ℝ) = fun ω => f (r ω) := by
    funext ω
    by_cases h' : r ω ∈ U <;> simp [f,h']
  rw [he,h.transfer f hf,restartMeasure,integral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  have hm : Measurable (fun ω => grow C r (u,ω)) :=
    h.image.comp (f := fun ω => (u,ω)) (by fun_prop)
  have hE : MeasurableSet {ω | grow C r (u,ω) ∈ U} := hU.preimage hm
  dsimp only
  rw [← integral_indicator_one hE]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h' : grow C r (u,ω) ∈ U <;> simp [f,h']

/-- Joint law of the count and every event of the entire remaining sequence. -/
theorem regeneration (h : Restart μ G C r) (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    (n : ℕ) {U : Set Path} (hU : MeasurableSet U) :
    μ.real (r ⁻¹' joint C t n U) = mass t n * μ.real (r ⁻¹' U) := by
  induction n generalizing t with
  | zero =>
    rw [h.slice (joint_meas _ _ _ hU)]
    let f := fun a : ℝ => μ.real {ω | grow C r (a,ω) ∈ U}
    calc
      _ = ∫ u in Ioc (0:ℝ) 1, (Ioc (0:ℝ) t).indicator (fun u => f (u/t)) u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        by_cases he : u ≤ t
        · simp only [joint_zero hc,he,true_and,indicator_of_mem (show u ∈ Ioc (0:ℝ) t from
            ⟨hu.1,he⟩),f]
        · simp [joint_zero hc,he]
      _ = ∫ u in Ioc (0:ℝ) t, f (u/t) := by
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (Ioc_subset_Ioc_right ht')]
      _ = _ := by
        rw [← intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_comp_div f ht.ne',
          zero_div,div_self ht.ne',intervalIntegral.integral_of_le zero_le_one,← h.slice hU]
        simp [mass]
  | succ n ih =>
    rw [h.slice (joint_meas _ _ _ hU)]
    let f := fun u : ℝ => mass (t/u) n * μ.real (r ⁻¹' U)
    calc
      _ = ∫ u in Ioc (0:ℝ) 1, (Ioc t 1).indicator f u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        by_cases he : t < u
        · rw [indicator_of_mem (show u ∈ Ioc t 1 from ⟨he,hu.2⟩)]
          simp only [joint_succ hc hu.1,he,true_and]
          exact ih (div_pos ht hu.1) ((div_le_one hu.1).mpr he.le)
        · simp [joint_succ hc hu.1,he]
      _ = ∫ u in Ioc t 1, f u := by
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (Ioc_subset_Ioc_left ht.le)]
      _ = _ := by unfold f; rw [integral_mul_const,mass_step ht ht']

theorem block_prob (h : Restart μ G C r) (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    (n : ℕ) : μ.real (r ⁻¹' block C t n) = mass t n := by
  simpa [joint] using h.regeneration hc ht ht' n MeasurableSet.univ

end Restart
assert_kernel_only Restart.regeneration
assert_kernel_only Restart.block_prob

assert_kernel_only Turns.block_meas
assert_kernel_only Turns.joint_meas
assert_kernel_only Turns.mass_step
assert_kernel_only Turns.joint_zero
assert_kernel_only Turns.joint_succ
assert_kernel_only Restart.slice
end TetraStereo.Engine.RingSaddle.Clock
end
