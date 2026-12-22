module

public import TetraStereo.Engine.RingRotorSplitWienerJoint

@[expose] public section

/-!
# The exponential martingale at fixed and range exits

No drifted process or change-of-measure theorem is assumed. We obtain
the tilt identities directly from the centered Gaussian increment law.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c x t : ℝ} {ω : Ω}

def weight (B : ℝ → Ω → ℝ) (k t : ℝ) (ω : Ω) := exp (k*B t ω - t*k^2/2)
def terminal (B : ℝ → Ω → ℝ) (k c : ℝ) (ω : Ω) := weight B k (time B c ω) ω

theorem weight_mean {X : Ω → ℝ} (ht : 0 ≤ t)
    (hg : HasLaw X (gaussianReal 0 t.toNNReal) μ) (k : ℝ) :
    (∫ ω, exp (k*X ω - t*k^2/2) ∂μ) = 1 := by
  simp_rw [exp_sub,integral_div]
  change mgf X μ k / _ = _
  rw [mgf_gaussianReal hg,zero_mul,zero_add,Real.coe_toNNReal _ ht,div_self (exp_pos _).ne']

theorem Process.weight_fair (H : Process μ ℱ B) (k : ℝ) : Fair μ ℱ (weight B k) := by
  have ha (u : ℝ) (hu : 0 ≤ u) : Measurable[ℱ u] (weight B k u) :=
    (continuous_exp.measurable.comp
      ((measurable_const.mul (H.adapted _ hu)).sub measurable_const))
  refine ⟨ha,fun ω => continuous_exp.comp ((continuous_const.mul (H.continuous ω)).sub
    ((continuous_id.mul continuous_const).div_const _)),?_,?_⟩
  · intro u hu
    by_contra hi
    exact one_ne_zero (((show (∫ ω, weight B k u ω ∂μ) = 1 from
      weight_mean hu ⟨(H.meas hu).aemeasurable, H.gaussian hu⟩ k).symm).trans (integral_undef hi))
  · intro s t hs hst A hA
    have he := H.factor hs hst hA (ha s hs)
      (show Measurable (fun z => exp (k*z - (t-s)*k^2/2)) by fun_prop)
    have hh (ω : Ω) : weight B k s ω * exp (k*(B t ω-B s ω) - (t-s)*k^2/2) =
        weight B k t ω := by
      rw [weight,weight,← exp_add]
      congr 1
      ring
    simp only [hh,weight_mean (X := fun ω => B t ω - B s ω) (sub_nonneg.mpr hst)
      ⟨((H.meas (hs.trans hst)).sub (H.meas hs)).aemeasurable, H.increments _ _ hs hst⟩ k,mul_one] at he
    exact he.symm

omit m in
theorem weight_le (k : ℝ) (ht : 0 ≤ t) (hb : |B t ω| ≤ c) :
    |weight B k t ω| ≤ exp (|k| * c) := by
  rw [weight,abs_of_pos (exp_pos _),exp_le_exp]
  refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

variable [IsProbabilityMeasure μ]

theorem Process.term_int (H : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ) :
    Integrable (terminal B k c) μ := by
  have hm : Measurable (terminal B k c) :=
    continuous_exp.measurable.comp ((measurable_const.mul (H.value_meas c)).sub
      (((H.time_meas c).mul measurable_const).div_const _))
  refine Integrable.of_bound hm.aestronglyMeasurable (exp (|k| * c)) ?_
  filter_upwards [H.path] with ω hw
  rw [Real.norm_eq_abs]
  exact weight_le k (hw.hit_nonneg c) (H.value_bound hc ω)

theorem Process.term_mean (H : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ) :
    (∫ ω, terminal B k c ω ∂μ) = 1 := by
  let R := exp (|k| * c) + 1
  have h := H.range_stop c
  have hd := H.arrival hc
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, |weight B k (cap (time B c) (arrived B c) n ω) ω| < R :=
    Eventually.of_forall fun ω => (weight_le k (h.cap_mem (by positivity) ω).1
      (H.range_bound hc (by positivity) ω)).trans_lt (lt_add_one _)
  have he := (H.weight_fair k).nested (H.range_stop 0) h (H.range_before hc)
    (H.range_stop 0).known_univ hd (show 0 < R by unfold R; positivity) hb
    (fun _ => Eventually.of_forall fun ω => (weight_le (c := c) k
      ((H.range_stop 0).cap_mem (by positivity) ω).1
      ((H.range_bound (le_refl 0) (by positivity) ω).trans hc)).trans_lt (lt_add_one _))
  have hz : ∀ᵐ ω ∂μ, weight B k (time B 0 ω) ω = 1 := by
    filter_upwards [H.path] with ω hw
    have h0 : time B 0 ω = 0 := le_antisymm
      ((hw.hit_le_iff 0 0).mpr ⟨0,⟨le_rfl,le_rfl⟩,0,⟨le_rfl,le_rfl⟩,abs_nonneg _⟩)
      (hw.hit_nonneg 0)
    simp [weight,h0,H.start]
  rw [setIntegral_univ,setIntegral_univ,integral_congr_ae hz,integral_const,probReal_univ,one_smul] at he
  exact he.symm


theorem Process.weight_exit (H : Process μ ℱ B) (hc : 0 ≤ c) (hx : x ∈ Icc 0 c)
    (he : Known ℱ (first B (x-c) x) (leaves B (x-c) x) E) (k : ℝ) :
    (∫ ω in E, terminal B k c ω ∂μ) = ∫ ω in E, weight B k (first B (x-c) x ω) ω ∂μ := by
  have ho := H.exit_before_range (x-c) x
  rw [show x-(x-c) = c by ring] at ho
  have hr := H.range_stop c
  have hs := H.exit_stop (x-c) x
  exact ((H.weight_fair k).nested hs hr ho he (H.arrival hc)
    (show 0 < exp (|k| * c)+1 by positivity)
    (fun _ => Eventually.of_forall fun ω => (weight_le k (hr.cap_mem (by positivity) ω).1
      (H.range_bound hc (by positivity) ω)).trans_lt (lt_add_one _))
    (fun _ => Eventually.of_forall fun ω => (weight_le (c := c) k
      (hs.cap_mem (by positivity) ω).1
      ((H.exit_cap (sub_nonpos.mpr hx.2) hx.1 (by positivity) ω).trans_eq
        (show x-(x-c) = c by ring))).trans_lt (lt_add_one _))).symm

assert_kernel_only Process.weight_exit
assert_kernel_only Process.term_mean
end TetraStereo.Engine.RingSaddle.Wiener
