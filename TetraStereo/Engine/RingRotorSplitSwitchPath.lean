module

public import TetraStereo.Engine.RingRotorSplitSwitchMesh
public import TetraStereo.Engine.RingRotorSplitExtremaMesh

@[expose] public section

/-!
# Connecting the sampled count and the Volterra equation to continuous paths

The signal may be modified on a single null event. Recovery of every
interval count is then pathwise, simultaneously on all positive intervals.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Switch
open Extrema
variable {Ω : Type*} {f : ℝ → ℝ} {y : ℝ → ℝ} {c d : ℝ}

theorem balance (h : Path f) (hy : ∀ x > 0, y x = 2 * mark f x - 1)
    (hc : 0 < c) (hd : c ≤ d) :
    d * y d + (∫ z in c..d, y z) =
      c * y c + 2 * (f (hit f d) - f (hit f c)) := by
  have hm : IntervalIntegrable (mark f) volume c d := by
    rw [intervalIntegrable_iff,uIoc_of_le hd]
    exact Integrable.of_bound h.mark_measurable.aestronglyMeasurable 1
      (Eventually.of_forall (Path.mark_bound f))
  have he : (∫ z in c..d, y z) = ∫ z in c..d, 2 * mark f z - 1 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    exact fun z hz => hy z (hc.trans_le hz.1)
  rw [he,intervalIntegral.integral_sub (hm.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,h.integral hc hd,
    h.endpoint hc,h.endpoint (hc.trans_le hd),hy c hc,hy d (hc.trans_le hd),smul_eq_mul]
  ring

variable {Y : ℝ → Ω → ℝ} {ω : Ω}

theorem mesh_exact (h : Path f) (hy : ∀ x > 0, Y x ω = 2 * mark f x - 1)
    (hc : 0 < c) (hd : c < d) :
    ∀ᶠ n in atTop, level Y c d n ω = (turns f c d).ncard := by
  obtain ⟨ε,hε,he⟩ := h.mesh_count hc hd.le
  have ht := Real.log_pos ((one_lt_div hc).mpr hd)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (grid_fine hc ht hε)] with n hn
  let r := grid c (Real.log (d/c)) (n+1)
  have hs := grid_incr hc ht (Nat.succ_pos n)
  have hr (i) : 0 < r i := by unfold r grid; positivity
  rw [← he (n+1) r (grid_zero ..) (grid_end hc hd n) (fun _ _ => hs (Nat.lt_succ_self _)) hn]
  unfold level sampled
  apply Finset.sum_congr rfl
  intro i _
  change (if Y (r i) ω = Y (r (i+1)) ω then (0:ℕ) else 1) = _
  simp only [hy _ (hr _),sub_left_inj,mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)]

theorem count_eq (h : Path f) (hy : ∀ x > 0, Y x ω = 2 * mark f x - 1)
    (hc : 0 < c) (hd : c < d) : count Y c d ω = (turns f c d).ncard :=
  count_stable (mesh_exact h hy hc hd)

assert_kernel_only balance
assert_kernel_only count_eq
end TetraStereo.Engine.RingSaddle.Switch
