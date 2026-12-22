module

public import TetraStereo.Engine.RingRotorSplitExitError

@[expose] public section

/-!
# Two levels of the same observed record

A finite-prefix estimate of joint survival. The correction to the product
of the marginals is the product of the two distances to the boundaries
of the intersection, divided by the product of the lengths.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.SplitExit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {K v a L D x y b R : ℝ} {n : ℕ} {N : Option ℕ}

def joint (μ : Measure Ω) (X : ℕ → Ω → ℝ) (a L D : ℝ) (N : Option ℕ) (x y : ℝ) :=
  μ.real {ω | x < exponent a L (fun i => X i ω) N ∧
    y < exponent a D (fun i => X i ω) N}

def pairValue {Ω : Type*} (u w : Ω → ℝ) (ω : Ω) := (1-u ω)*(1-w ω)

theorem Clock.joint_int (H : Clock μ X K v) (a L D x y : ℝ) (N : Option ℕ) :
    let p := pairValue (report X a L N x) (report X a D N y)
    Integrable p μ ∧ (∫ ω, p ω ∂μ) = joint μ X a L D N x y := by
  let E := {ω | x < exponent a L (fun i => X i ω) N ∧
    y < exponent a D (fun i => X i ω) N}
  have he : MeasurableSet E :=
    (measurableSet_lt measurable_const (exponent_measurable H.measurable a L N)).inter
    (measurableSet_lt measurable_const (exponent_measurable H.measurable a D N))
  have hw : pairValue (report X a L N x) (report X a D N y) =
      E.indicator (1 : Ω → ℝ) := by
    funext ω
    simp only [pairValue,report,below,E,indicator,mem_ofPred_eq,Pi.one_apply]
    split_ifs <;> simp_all only [not_le,zero_mul,one_mul,sub_zero,sub_self,mul_zero] <;> grind
  simp only [hw]
  exact ⟨(integrable_const (1:ℝ)).indicator he,integral_indicator_one he⟩

theorem Clock.proxy_int (H : Clock μ X K v)
    (hL : 0 < L) (hD : 0 < D) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (n : ℕ) :
    let p := pairValue (approxCDF X L n x) (approxCDF X D n y)
    Integrable p μ ∧ (∫ ω, p ω ∂μ) =
      (1-x)*(1-y) + (∫ ω, stopped X L (x*L) n ω * stopped X D (y*D) n ω ∂μ)/(L*D) := by
  let s := stopped X L (x*L) n
  let t := stopped X D (y*D) n
  have hh := level_mem hL hx
  have hg := level_mem hD hy
  have hs := (bounded_integrable (stopped_measurable H.measurable L (x*L) n)
    (H.norm_bound hh n)).1
  have ht := (bounded_integrable (stopped_measurable H.measurable D (y*D) n)
    (H.norm_bound hg n)).1
  have hm := H.cross_int hh hg n n
  have hu : Integrable (fun ω => ((1-y)/L)*s ω + ((1-x)/D)*t ω) μ :=
    (hs.const_mul _).add (ht.const_mul _)
  have hw : Integrable (fun ω => (1-x)*(1-y) + (s ω*t ω)/(L*D)) μ :=
    (integrable_const _).add (hm.div_const _)
  have eq : pairValue (approxCDF X L n x) (approxCDF X D n y) =
      fun ω => ((1-y)/L)*s ω + ((1-x)/D)*t ω +
        ((1-x)*(1-y) + (s ω*t ω)/(L*D)) := by
    funext ω
    unfold pairValue approxCDF s t
    field_simp
    ring
  rw [eq]
  refine ⟨hu.add hw,?_⟩
  rw [integral_add hu hw,integral_add (hs.const_mul _) (ht.const_mul _),
    integral_add (integrable_const _) (hm.div_const _), integral_const_mul, integral_const_mul,
    H.stopped_mean hh n,H.stopped_mean hg n, integral_div,integral_const,probReal_univ,
    one_smul,mul_zero,mul_zero,add_zero,zero_add]

theorem pair_diff {u w s t : ℝ} (hw : |1-w| ≤ 1) (hs : |1-s| ≤ 3) :
    |(1-u)*(1-w)-(1-s)*(1-t)| ≤ |u-s| + 3*|w-t| := by
  rw [show (1-u)*(1-w)-(1-s)*(1-t) = (s-u)*(1-w)+(1-s)*(t-w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm s,abs_sub_comm t]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hw)
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _))

theorem Clock.joint_error (H : Clock μ X K v) (ha : 0 ≤ a) (hL : 0 < L) (hD : 0 < D)
    (hK : K ≤ L) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hn : 0 < n) (hb : beyond n N) :
    |joint μ X a L D N x y -
      ((1-x)*(1-y) + (∫ ω, stopped X L (x*L) n ω * stopped X D (y*D) n ω ∂μ)/(L*D))| ≤
      5*budget a K v L n + 15*budget a K v D n := by
  let p := pairValue (report X a L N x) (report X a D N y)
  let f := pairValue (approxCDF X L n x) (approxCDF X D n y)
  obtain ⟨hi,he⟩ := H.joint_int a L D x y N
  obtain ⟨hj,hg⟩ := H.proxy_int hL hD hx hy n
  have hu : Integrable (fun ω => |report X a L N x ω - approxCDF X L n x ω|) μ :=
    ((H.report_int a L x N).1.sub (H.approx_int hL hx n)).abs
  have ht : Integrable (fun ω => |report X a D N y ω - approxCDF X D n y ω|) μ :=
    ((H.report_int a D y N).1.sub (H.approx_int hD hy n)).abs
  have hd : Integrable (fun ω => |p ω - f ω|) μ := (hi.sub hj).abs
  have hw := integral_mono_ae hd (hu.add (ht.const_mul 3)) (by
    filter_upwards [H.norm_bound (level_mem hL hx) n] with ω hω
    apply pair_diff
    · have hb' : report X a D N y ω ∈ Icc (0:ℝ) 1 := below_mem ..
      exact abs_le.mpr ⟨by linarith [hb'.2],by linarith [hb'.1]⟩
    · unfold approxCDF
      obtain ⟨hl,hr⟩ := abs_le.mp hω
      rw [abs_le]
      constructor <;> field_simp <;>
        nlinarith only [hl,hr,hL,hK,mul_nonneg hx.1 hL.le,
          mul_le_of_le_one_left hL.le hx.2])
  simp only [Pi.add_apply] at hw
  rw [integral_add hu (ht.const_mul _),integral_const_mul] at hw
  have hi' := (abs_integral_le_integral_abs (μ := μ) (f := fun ω => p ω-f ω)).trans hw
  rw [← he,← hg,← integral_sub hi hj]
  refine hi'.trans ?_
  linarith only [H.approx_error ha hL hx hn hb,H.approx_error ha hD hy hn hb]

assert_kernel_only Clock.joint_error
end TetraStereo.Engine.RingSaddle.SplitExit
