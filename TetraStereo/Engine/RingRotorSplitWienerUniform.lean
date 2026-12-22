module

public import TetraStereo.Engine.RingRotorSplitWienerBarrier

@[expose] public section

/-!
# The range maximum is exactly uniform

Use two deterministic inclusions first. Equality of the first-exit event
with a strict maximum threshold is obtained almost surely only after a
squeeze. This avoids imposing any instant-crossing theorem.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {x c : ℝ} {ω : Ω}

def topAt (B : ℝ → Ω → ℝ) (c : ℝ) (ω : Ω) := Extrema.high (track B ω) c

def over (B : ℝ → Ω → ℝ) (c x : ℝ) := {ω | x < topAt B c ω}

theorem Process.exit_le (H : Process μ ℱ B) (hp : Extrema.Path (track B ω))
    (c x : ℝ) :
    ω ∈ leaves B (x-c) x ∧ first B (x-c) x ω ≤ time B c ω := by
  have he := H.exit_before_range (x-c) x
  rw [show x-(x-c) = c by ring] at he
  exact he _ (hp.hit_nonneg c) (show ω ∈ reached (time B c) (arrived B c) (time B c ω)
    from ⟨hp.attained c,le_refl (time B c ω)⟩)

theorem Process.upper_le_high (H : Process μ ℱ B) (hp : Extrema.Path (track B ω))
    (hw : ω ∈ upper B (x-c) x) : x ≤ topAt B c ω := by
  obtain ⟨he,hf⟩ := H.exit_le hp c x
  exact le_trans (show x ≤ exitValue B (x-c) x ω from Eq.ge hw)
    (hp.le_high ⟨(H.first_exit he).1.1,hf⟩)

theorem Process.high_upper (H : Process μ ℱ B) (hp : Extrema.Path (track B ω))
    (hx : x ∈ Icc 0 c) (ho : ω ∈ over B c x) : ω ∈ upper B (x-c) x := by
  obtain ⟨he,hf⟩ := H.exit_le hp c x
  rcases H.at_boundary (sub_nonpos.mpr hx.2) hx.1 he with hl|hh
  · have hle : Extrema.low (track B ω) c ≤ exitValue B (x-c) x ω :=
      hp.low_le ⟨(H.first_exit he).1.1,hf⟩
    change x < Extrema.high (track B ω) c at ho
    linarith [hp.range_eq (hx.1.trans hx.2)]
  · exact hh

variable [IsProbabilityMeasure μ]

theorem Process.upper_width (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c) :
    μ.real (upper B (x-c) x) = (c-x)/c := by
  rw [H.upper_probability (sub_nonpos.mpr hx.2) hx.1 (by linarith)]
  ring


theorem Process.uniform (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c) :
    μ.real (over B c x) = (c-x)/c := by
  apply le_antisymm
  · rw [← H.upper_width hc hx]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (H.path.mono fun _ hp => H.high_upper hp hx))
  · by_contra! hh
    let q := μ.real (over B c x)
    have hq : 0 ≤ q := measureReal_nonneg
    have hlt : x < c-c*q := by linarith [(lt_div_iff₀ hc).mp hh]
    obtain ⟨y,hy,hy'⟩ := exists_between hlt
    have hyc : y ∈ Icc 0 c :=
      ⟨hx.1.trans hy.le,hy'.le.trans (sub_le_self _ (mul_nonneg hc.le hq))⟩
    have hle : μ.real (upper B (y-c) y) ≤ q := ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (H.path.mono fun _ hp hw => hy.trans_le (H.upper_le_high hp hw)))
    rw [H.upper_width hc hyc] at hle
    linarith [(div_le_iff₀ hc).mp hle]

theorem Process.over_ae (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c) :
    over B c x =ᵐ[μ] upper B (x-c) x := by
  apply ae_eq_of_ae_subset_of_measure_ge (H.path.mono fun _ hp => H.high_upper hp hx)
  · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact ((H.upper_width hc hx).trans (H.uniform hc hx).symm).le
  · exact (measurableSet_lt (measurable_const (a := x)) (H.high_meas c)).nullMeasurableSet
  · exact measure_ne_top _ _

theorem Process.tail_moment (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c) :
    (∫ ω in over B c x, B (time B c ω) ω ∂μ) = ((c-x)/c)*x := by
  have he := H.exit_sample (sub_nonpos.mpr hx.2) hx.1 (H.exit_known (x-c) x)
  rw [show x-(x-c) = c by ring] at he
  rw [setIntegral_congr_set (H.over_ae hc hx),he,← H.upper_width hc hx]
  have hm := H.upper_meas (x-c) x
  rw [setIntegral_congr_fun hm (show EqOn (exitValue B (x-c) x) (fun _ => x)
    (upper B (x-c) x) from fun _ hw => hw),setIntegral_const,smul_eq_mul]

assert_kernel_only Process.uniform
assert_kernel_only Process.tail_moment
end TetraStereo.Engine.RingSaddle.Wiener
