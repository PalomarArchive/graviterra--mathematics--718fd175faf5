module

public import TetraStereo.Engine.RingRotorSplitWienerDuration
public import TetraStereo.Engine.RingRotorSplitExitMixture

@[expose] public section

/-!
# The exact two-scale Brownian survival law

The two upper-rectangle probabilities agree with the same explicit
mixture that arises as the molecular information scaling limit.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {x y c : ℝ}

theorem Process.joint (H : Process μ ℱ B) (hc : 1 < c)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    μ.real (over B 1 x ∩ over B c (c*y)) = SplitExit.survival c x y := by
  have hp := zero_lt_one.trans hc
  have hz : c*y ∈ Icc 0 c := ⟨mul_nonneg hp.le hy.1,mul_le_of_le_one_right hp.le hy.2⟩
  rw [SplitExit.branches hc]
  split
  · next hl =>
    refine (measureReal_congr (t := over B 1 x) ?_).trans ?_
    · filter_upwards [H.path] with ω hw
      exact ⟨fun h => h.1,fun h =>
        ⟨h,(hl.trans_lt h).trans_le (hw.high_mono hc.le)⟩⟩
    · rw [H.uniform zero_lt_one hx,div_one]
  split
  · next hu =>
    refine (measureReal_congr (t := over B c (c*y)) ?_).trans ?_
    · filter_upwards [H.path] with ω hw
      refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
      change x < Extrema.high (track B ω) 1
      change c*y < Extrema.high (track B ω) c at h
      linarith [hw.range_eq hp.le,hw.range_eq zero_le_one,hw.low_anti hc.le]
    · rw [H.uniform hp hz]
      field_simp
  · next hl hu =>
    have he : (over B 1 x ∩ over B c (c*y) : Set Ω) =ᵐ[μ]
        (upper B (x-1) x ∩ upper B (c*y-c) (c*y) : Set Ω) := by
      filter_upwards [H.over_ae zero_lt_one hx,H.over_ae hp hz] with ω h₁ h₂
      exact and_congr h₁ h₂
    have hr := H.conditional_exit (sub_nonpos.mpr hx.2) hx.1
      (show c*y-c ≤ x-1 by linarith) (le_of_not_ge hl)
      (show c*y-c < c*y by linarith) (H.exit_known (x-1) x)
    rw [measureReal_congr he,hr,inter_self,H.upper_width zero_lt_one hx]
    field_simp
    ring

theorem Process.joint_mixture (H : Process μ ℱ B) (hc : 1 < c)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    μ.real {ω | x < topAt B 1 ω ∧ y < topAt B c ω / c} =
      ∫ u in Ioc x 1, (SplitExit.conditionalLaw c u).real (Ioi y) := by
  rw [SplitExit.disintegration hc hx hy,← H.joint hc hx hy]
  congr 1
  ext ω
  simp only [over,mem_ofPred_eq,mem_inter_iff,lt_div_iff₀ (zero_lt_one.trans hc),mul_comm y c]

assert_kernel_only Process.joint_mixture
end TetraStereo.Engine.RingSaddle.Wiener
