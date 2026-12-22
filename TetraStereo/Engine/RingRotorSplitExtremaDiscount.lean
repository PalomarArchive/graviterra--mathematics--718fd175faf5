module

public import TetraStereo.Engine.RingRotorSplitWienerLaplace
public import TetraStereo.Engine.RingRotorSplitSwitchSign
public import TetraStereo.Engine.RingRotorSplitExtremaSlope

@[expose] public section

/-!
# Removing the upper record from a stopped exponential martingale

First range times use incoming marks. The upper record's left derivative determines
the exponential factor on the entire range interval. Joint integrability
is obtained by sampling from the left on a countable grid.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} {B : ℝ → Ω → ℝ} {c d z : ℝ} {ω : Ω}

def factor (B : ℝ → Ω → ℝ) (k z : ℝ) (ω : Ω) := Real.exp (-k * topAt B z ω)
def rate (B : ℝ → Ω → ℝ) (k z : ℝ) (ω : Ω) :=
  Wiener.factor B k z ω * Extrema.mark (track B ω) z

private theorem flip (h : Extrema.Path (track B ω)) {x : ℝ} (hx : 0 < -x) (k : ℝ) :
    HasDerivWithinAt (fun y => Wiener.factor B k (-y) ω) (k * rate B k (-x) ω) (Ioi x) x := by
  let m := Extrema.mark (track B ω) (-x)
  let a := -k * topAt B (-x) ω
  have ht : Tendsto (fun z : ℝ => -z) (𝓝[>] x) (𝓝[<] (-x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact neg_lt_neg (show x < z from hz)
  have hd : HasDerivAt (fun y => exp (a + k*m*(y-x))) (k * rate B k (-x) ω) x := by
    convert ((((hasDerivAt_id' x).sub_const x).const_mul (k*m)).const_add a).exp using 1
    simp only [rate,factor,a,m,sub_self,mul_zero,add_zero,mul_one]
    ring
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp [factor,a])
  filter_upwards [ht.eventually (h.left_affine hx)] with y hy
  unfold factor topAt
  rw [hy]
  congr 1
  unfold a topAt m
  ring

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}

theorem Process.factor_le (P : Process μ ℱ B) (hp : Extrema.Path (track B ω))
    (hz : 0 ≤ z) (k : ℝ) : |Wiener.factor B k z ω| ≤ exp (|k| * z) := by
  have h := P.top_mem hz hp
  rw [Wiener.factor, abs_of_pos (exp_pos _), exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (neg_le_abs k) h.1).trans
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg k))

theorem Process.rate_le (P : Process μ ℱ B) (hp : Extrema.Path (track B ω))
    (hz : 0 ≤ z) (hd : z ≤ d) (k : ℝ) : ‖rate B k z ω‖ ≤ exp (|k| * d) := by
  rw [rate,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Extrema.Path.mark_bound _ _)).trans ?_
  rw [Real.norm_eq_abs]
  exact (P.factor_le hp hz k).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (abs_nonneg k)))

theorem Process.factor_path (P : Process μ ℱ B) (hc : 0 < c) (hcd : c ≤ d) (k : ℝ)
    (h : Extrema.Path (track B ω)) :
    Wiener.factor B k d ω = Wiener.factor B k c ω - k * ∫ z in c..d, rate B k z ω := by
  have hi : IntegrableOn (fun y => k * rate B k (-y) ω) (Icc (-d) (-c)) volume := by
    have hm : Measurable (fun y => rate B k (-y) ω) :=
      (measurable_const.mul (h.high_mono.measurable.comp measurable_neg)).exp.mul
        (h.mark_measurable.comp measurable_neg)
    apply Integrable.const_mul
    refine Integrable.of_bound hm.aestronglyMeasurable (exp (|k| * d)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact P.rate_le h (by linarith [hy.2]) (by linarith [hy.1]) k
  have ht : ContinuousOn (fun y => Wiener.factor B k (-y) ω) (Icc (-d) (-c)) := by
    intro y hy
    have hh : ContinuousAt (fun x => topAt B (-x) ω) y :=
      (h.high_cont (show 0 < -y by linarith [hy.2])).comp continuous_neg.continuousAt
    have ha : ContinuousAt (fun x => -k * topAt B (-x) ω) y := continuousAt_const.mul hh
    exact (Real.continuous_exp.continuousAt.comp ha).continuousWithinAt
  have hf := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real
    (neg_le_neg hcd) ht (fun x hx => flip h (by linarith [hx.2]) k) hi
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun x => rate B k x ω),neg_neg,neg_neg] at hf
  linarith

variable [IsProbabilityMeasure μ]

theorem Process.factor_bound (P : Process μ ℱ B) (hz : 0 < z) (k : ℝ) :
    ∀ᵐ ω ∂μ, |Wiener.factor B k z ω| ≤ Real.exp (|k| * z) :=
  P.path.mono fun _ hp => P.factor_le hp hz.le k

theorem Process.factor_sub (P : Process μ ℱ B) (hc : 0 < c) (hcd : c ≤ d) (k : ℝ) :
    ∀ᵐ ω ∂μ, Wiener.factor B k d ω = Wiener.factor B k c ω - k * ∫ z in c..d, rate B k z ω :=
  P.path.mono fun _ hp => P.factor_path hc hcd k hp

omit [IsProbabilityMeasure μ] in
theorem Process.factor_meas (P : Process μ ℱ B) (k z : ℝ) : Measurable (Wiener.factor B k z) :=
  (measurable_const.mul (P.high_meas z)).exp

omit [IsProbabilityMeasure μ] in
theorem Process.rate_meas (P : Process μ ℱ B) (k z : ℝ) : Measurable (rate B k z) :=
  (P.factor_meas k z).mul (P.mark_meas z)

set_option maxHeartbeats 280000 in
theorem Process.rate_int (P : Process μ ℱ B) (hc : 0 < c) (hcd : c ≤ d) (k : ℝ) (E : Set Ω) :
    Integrable (Function.uncurry (fun z ω => rate B k z ω * terminal B k d ω))
      ((volume.restrict (uIoc c d)).prod (μ.restrict E)) := by
  rw [uIoc_of_le hcd]
  let ν := (volume.restrict (Ioc c d)).prod (μ.restrict E)
  have ha : ∀ᵐ p ∂ν, Extrema.Path (track B p.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae P.path)
  have hb : ∀ᵐ p ∂ν, p.1 ∈ Ioc c d :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hm : AEMeasurable (Function.uncurry (rate B k)) ν := by
    let grid (n : ℕ) (p : ℝ × Ω) := rate B k ((⌊(n:ℝ)*p.1⌋₊ : ℝ)/n - 1/n) p.2
    refine aemeasurable_of_tendsto_metrizable_ae' (f := grid) ?_ ?_
    · intro n
      have h : Measurable (fun p : ℕ × Ω => rate B k ((p.1:ℝ)/n - 1/n) p.2) :=
        measurable_from_prod_countable_right fun i => P.rate_meas k ((i:ℝ)/n - 1/n)
      have hg : Measurable (fun p : ℝ × Ω => (⌊(n:ℝ)*p.1⌋₊,p.2)) :=
        ((measurable_const.mul measurable_fst).nat_floor).prodMk measurable_snd
      exact (h.comp hg).aemeasurable
    · filter_upwards [ha,hb] with p hp hz
      have hx := hc.trans hz.1
      have hr : Tendsto (Extrema.high (track B p.2)) (𝓝[<] p.1)
          (𝓝 (Extrema.high (track B p.2) p.1)) :=
        (hp.high_cont hx).tendsto.mono_left nhdsWithin_le_nhds
      have ht := hr.const_mul (-k)
      exact (((Real.continuous_exp.tendsto _).comp ht).mul (hp.mark_left hx)).comp (Switch.left_grid hx)
  have ht : Measurable (terminal B k d) :=
    ((measurable_const.mul (P.value_meas d)).sub
      (((P.time_meas d).mul measurable_const).div_const _)).exp
  refine Integrable.of_bound (hm.mul (ht.comp measurable_snd).aemeasurable).aestronglyMeasurable
    (exp (|k| * d) * exp (|k| * d)) ?_
  filter_upwards [ha,hb] with p hp hz
  have hd := hc.le.trans hcd
  change ‖rate B k p.1 p.2 * terminal B k d p.2‖ ≤ _
  rw [norm_mul]
  refine mul_le_mul (P.rate_le hp (hc.trans hz.1).le hz.2 k) ?_ (norm_nonneg _) (exp_pos _).le
  rw [Real.norm_eq_abs]
  exact weight_le k (hp.hit_nonneg d) (P.value_bound hd _)

assert_kernel_only Process.factor_bound
assert_kernel_only Process.factor_sub
assert_kernel_only Process.rate_int
end TetraStereo.Engine.RingSaddle.Wiener
end
