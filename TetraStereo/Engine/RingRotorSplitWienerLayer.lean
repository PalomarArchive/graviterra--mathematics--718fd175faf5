module

public import TetraStereo.Engine.RingRotorSplitWienerTilt

@[expose] public section

/-!
# Integrating a tilted range-maximum tail

The signed exponential layer pairs the tilted terminal martingale with
the negative exponential of the maximum. Its expectation is 2/(1+exp(kc)).
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {c x k : ℝ} {ω : Ω}

def densityLayer (k x : ℝ) := -k * exp (-k*x)

def tiltedLayer (B : ℝ → Ω → ℝ) (k c x : ℝ) (ω : Ω) :=
  if x < topAt B c ω then densityLayer k x * terminal B k c ω else 0

def pairedWeight (B : ℝ → Ω → ℝ) (k c : ℝ) (ω : Ω) :=
  exp (-k * topAt B c ω) * terminal B k c ω

theorem layer_antiderivative (hc : 0 < c) (hk : k ≠ 0) :
    (∫ x in (0:ℝ)..c, densityLayer k x *
      ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1))) = 2/(1+exp (k*c)) - 1 := by
  let F := fun x : ℝ => (exp (2*k*c)*exp (-k*x)+exp (k*x))/(exp (2*k*c)-1)
  have hf (x : ℝ) : HasDerivAt F (densityLayer k x *
      ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1))) x := by
    have hd := (((((hasDerivAt_id' x).const_mul (-k)).exp).const_mul (exp (2*k*c))).add
      ((hasDerivAt_id' x).const_mul k).exp).div_const (exp (2*k*c)-1)
    convert hd using 1
    unfold densityLayer
    have he : exp (k*x) = exp (-k*x)*exp (2*k*x) := by rw [← exp_add]; congr 1; ring
    rw [he]
    ring
  have hD : exp (2*k*c)-1 ≠ 0 := sub_ne_zero.mpr (by
    rw [Ne,exp_eq_one_iff]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hk) hc.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hf x)
    (Continuous.intervalIntegrable (by unfold densityLayer; fun_prop) _ _)]
  unfold F
  rw [← exp_add,show 2*k*c + -k*c = k*c by ring,mul_zero,mul_zero,exp_zero]
  have he : exp (2*k*c) = exp (k*c)^2 := by rw [sq,← exp_add]; congr 1; ring
  rw [he] at hD ⊢
  field_simp
  ring

theorem Process.layer_tilt_path (H : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ)
    (hp : Extrema.Path (track B ω)) :
    (∫ x in (0:ℝ)..c, tiltedLayer B k c x ω) = pairedWeight B k c ω - terminal B k c ω := by
  let X := topAt B c ω
  have hx : X ∈ Icc 0 c := H.top_mem hc hp
  have he : (fun x => tiltedLayer B k c x ω) =
      (Iio X).indicator (fun x => densityLayer k x * terminal B k c ω) := by
    funext x
    simp [indicator,tiltedLayer,X]
  have hs : Ioc (0:ℝ) c ∩ Iio X = Ioo 0 X := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hx.2⟩,h.2⟩⟩
  have hf (x : ℝ) : HasDerivAt (fun y => exp (-k*y)) (densityLayer k x) x := by
    simpa only [densityLayer,mul_one,mul_comm] using ((hasDerivAt_id' x).const_mul (-k)).exp
  rw [intervalIntegral.integral_of_le hc,he,setIntegral_indicator measurableSet_Iio,hs,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => exp (-k*y)) (fun x _ => hf x)
      (Continuous.intervalIntegrable (by unfold densityLayer; fun_prop) _ _),
    mul_zero,exp_zero,pairedWeight]
  unfold X
  ring


variable [IsProbabilityMeasure μ]

theorem Process.layer_tilt_mean (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c)
    (hk : k ≠ 0) :
    (∫ ω, tiltedLayer B k c x ω ∂μ) = densityLayer k x *
      ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1)) := by
  have he : tiltedLayer B k c x = (over B c x).indicator
      (fun ω => densityLayer k x * terminal B k c ω) := by
    funext ω
    simp only [over,indicator,tiltedLayer,mem_ofPred_eq]
    by_cases h : x < topAt B c ω <;> simp [h]
  have hm : MeasurableSet (over B c x) := measurableSet_lt measurable_const (H.high_meas c)
  rw [he,integral_indicator hm,integral_const_mul,H.tilted_tail hc hx hk]

theorem Process.layer_tilt_integrable (H : Process μ ℱ B) (hc : 0 < c) (k : ℝ) :
    Integrable (Function.uncurry (tiltedLayer B k c)) ((volume.restrict (uIoc 0 c)).prod μ) := by
  have hm : Measurable (topAt B c) := H.high_meas c
  have he : Function.uncurry (tiltedLayer B k c) =
      {p : ℝ × Ω | p.1 < topAt B c p.2}.indicator
        (fun p => densityLayer k p.1 * terminal B k c p.2) := by
    funext p
    simp only [Function.uncurry,tiltedLayer,indicator,mem_ofPred_eq]
  rw [he]
  have hi : IntervalIntegrable (densityLayer k) volume 0 c :=
    Continuous.intervalIntegrable (by unfold densityLayer; fun_prop) _ _
  rw [intervalIntegrable_iff] at hi
  exact (hi.mul_prod (H.term_int hc.le k)).indicator
    (measurableSet_lt measurable_fst (hm.comp measurable_snd))

theorem Process.paired_transform (H : Process μ ℱ B) (hc : 0 < c) (hk : k ≠ 0) :
    Integrable (pairedWeight B k c) μ ∧
      (∫ ω, pairedWeight B k c ω ∂μ) = 2/(1+exp (k*c)) := by
  have hi := H.layer_tilt_integrable hc k
  have hf := intervalIntegral_integral_swap hi
  have hl : (∫ x in (0:ℝ)..c, ∫ ω, tiltedLayer B k c x ω ∂μ) =
      ∫ x in (0:ℝ)..c, densityLayer k x * ((exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc.le]
    exact fun _ hx => H.layer_tilt_mean hc hx hk
  rw [uIoc_of_le hc.le] at hi
  have hj : Integrable (fun ω => ∫ x in (0:ℝ)..c, tiltedLayer B k c x ω) μ := by
    simp_rw [intervalIntegral.integral_of_le hc.le]
    exact hi.integral_prod_right
  have hq : Integrable (pairedWeight B k c) μ :=
    (hj.add (H.term_int hc.le k)).congr (H.path.mono (fun ω hp => by
      rw [Pi.add_apply,H.layer_tilt_path hc.le k hp,sub_add_cancel]))
  rw [hl,layer_antiderivative hc hk,
    integral_congr_ae (H.path.mono fun _ hp => H.layer_tilt_path hc.le k hp),
    integral_sub hq (H.term_int hc.le k),H.term_mean hc.le] at hf
  exact ⟨hq,sub_left_inj.mp hf.symm⟩

assert_kernel_only Process.paired_transform
end TetraStereo.Engine.RingSaddle.Wiener
