module

public import TetraStereo.Engine.RingRotorSplitWienerLayer

@[expose] public section

/-!
# Exact Laplace transform and upper/lower splitting at the first range

Multiplying by a function of the terminal maximum removed it from the
exponential martingale. The two opposite tilts give two linear equations
for the upper and lower contributions, without a reflection assumption.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {c k : ℝ} {ω : Ω}

def discount (B : ℝ → Ω → ℝ) (k c : ℝ) (ω : Ω) := exp (-(time B c ω * k^2/2))

def finishUp (B : ℝ → Ω → ℝ) (c : ℝ) := {ω | Extrema.mark (track B ω) c = 1}

theorem Process.up_meas (H : Process μ ℱ B) (c : ℝ) : MeasurableSet (finishUp B c) :=
  measurableSet_eq_fun (H.mark_meas c) measurable_const

omit m in
theorem paired_value (hc : 0 < c) (hp : Extrema.Path (track B ω)) (k : ℝ) :
    pairedWeight B k c ω = (finishUp B c).indicator (discount B k c) ω +
      exp (-(k*c)) * (finishUp B c)ᶜ.indicator (discount B k c) ω := by
  have he : B (time B c ω) ω =
      topAt B c ω - c * (1-Extrema.mark (track B ω) c) := hp.endpoint hc
  unfold pairedWeight terminal weight
  rw [← exp_add,he]
  rcases Extrema.mark_cases (track B ω) c with hm|hm
  · simp only [indicator,finishUp,mem_ofPred_eq,mem_compl_iff,hm,zero_ne_one,
      ite_false,not_false_eq_true,ite_true,zero_add,discount,← exp_add]
    congr 1
    ring
  · simp [indicator,finishUp,hm,discount]
    ring

variable [IsProbabilityMeasure μ]

theorem Process.discount_int (H : Process μ ℱ B) (c k : ℝ) :
    Integrable (discount B k c) μ := by
  have hm : Measurable (discount B k c) := continuous_exp.measurable.comp
    ((((H.time_meas c).mul measurable_const).div_const _).neg)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [H.path] with ω hp
  have hx : 0 ≤ time B c ω := hp.hit_nonneg c
  rw [Real.norm_eq_abs,discount,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem Process.discount_pair (H : Process μ ℱ B) (hc : 0 < c) (hk : k ≠ 0) :
    (∫ ω in finishUp B c, discount B k c ω ∂μ) +
      exp (-(k*c)) * (∫ ω in (finishUp B c)ᶜ, discount B k c ω ∂μ) = 2/(1+exp (k*c)) := by
  have he := (H.paired_transform hc hk).2
  have hm := H.up_meas c
  have hi := H.discount_int c k
  rw [integral_congr_ae (H.path.mono (fun ω hw => paired_value hc hw k)),
    integral_add (hi.indicator hm) ((hi.indicator hm.compl).const_mul _),
    integral_const_mul,integral_indicator hm,integral_indicator hm.compl] at he
  exact he

theorem split_equations {u l q : ℝ} (hq : 1 < q)
    (hp : u + q⁻¹*l = 2/(1+q)) (hn : u + q*l = 2/(1+q⁻¹)) :
    u = l ∧ u+l = 2/(1+(q+q⁻¹)/2) := by
  have hpos : 0 < q := zero_lt_one.trans hq
  have he : 2/(1+q⁻¹) = q * (2/(1+q)) := by field_simp; ring
  rw [he,← hp,mul_add,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul] at hn
  have hu : u = l := by
    apply (mul_left_cancel₀ (sub_pos.mpr hq).ne')
    linarith
  refine ⟨hu,?_⟩
  rw [← hu] at hp ⊢
  have hyd : (1+q⁻¹)*u = 2/(1+q) := by linarith
  rw [show u = (2/(1+q))/(1+q⁻¹) by apply (eq_div_iff (by positivity)).mpr; rwa [mul_comm]]
  field_simp
  ring


theorem Process.split_transform (H : Process μ ℱ B) (hc : 0 < c) (hk : 0 < k) :
    (∫ ω in finishUp B c, discount B k c ω ∂μ) =
      (∫ ω in (finishUp B c)ᶜ, discount B k c ω ∂μ) ∧
    (∫ ω, discount B k c ω ∂μ) = 2/(1+cosh (k*c)) := by
  have hp := H.discount_pair hc hk.ne'
  have hn := H.discount_pair hc (neg_ne_zero.mpr hk.ne')
  rw [exp_neg] at hp
  have he : discount B (-k) c = discount B k c := by
    funext ω
    simp [discount]
  rw [he,neg_mul,neg_neg,exp_neg] at hn
  rw [← integral_add_compl (H.up_meas c) (H.discount_int c k),cosh_eq,exp_neg]
  exact split_equations (one_lt_exp_iff.mpr (mul_pos hk hc)) hp hn

theorem Process.laplace (H : Process μ ℱ B) (hc : 0 < c) {s : ℝ} (hs : 0 < s) :
    (∫ ω, exp (-(s * time B c ω)) ∂μ) = 2/(1+cosh (√(2*s)*c)) := by
  have he : discount B (√(2*s)) c = fun ω => exp (-(s*time B c ω)) := by
    funext ω
    unfold discount
    rw [sq_sqrt (by positivity)]
    congr 1
    ring
  rw [← he]
  exact (H.split_transform hc (by positivity)).2

assert_kernel_only Process.laplace
assert_kernel_only Process.split_transform
end TetraStereo.Engine.RingSaddle.Wiener
