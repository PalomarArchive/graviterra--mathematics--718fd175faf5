module

public import TetraStereo.Engine.RingRotorSplitWienerWeight

@[expose] public section

/-!
# Exact tilted maximum law, without a stochastic change of time

The ratio of the two opposite exponential martingales is constant on
each side of a fixed interval exit. The two boundary equations and the
two normalizations determine the weighted upper tail.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {E : Set Ω} {c x k : ℝ}

theorem Process.opposite (H : Process μ ℱ B) (hc : 0 ≤ c) (hx : x ∈ Icc 0 c)
    (he : Known ℱ (first B (x-c) x) (leaves B (x-c) x) E)
    {z : ℝ} (hz : ∀ᵐ ω ∂μ, ω ∈ E → exitValue B (x-c) x ω = z) (k : ℝ) :
    (∫ ω in E, terminal B k c ω ∂μ) =
      exp (2*k*z) * ∫ ω in E, terminal B (-k) c ω ∂μ := by
  rw [H.weight_exit hc hx he,H.weight_exit hc hx he,← integral_const_mul]
  have ha := H.exit_finite (sub_nonpos.mpr hx.2) hx.1
  have hm : NullMeasurableSet E μ := by
    refine ⟨_,he.visible_on_finite,?_⟩
    filter_upwards [ha] with ω hw
    exact ⟨fun h => ⟨hw,h⟩,fun h => h.2⟩
  refine setIntegral_congr_ae₀ hm ?_
  filter_upwards [hz] with ω hw
  intro h
  rw [weight,weight,← exp_add,← hw h,exitValue]
  congr 1
  ring

theorem Process.tilted_tail (H : Process μ ℱ B) (hc : 0 < c) (hx : x ∈ Icc 0 c)
    (hk : k ≠ 0) :
    (∫ ω in over B c x, terminal B k c ω ∂μ) =
      (exp (2*k*c)-exp (2*k*x))/(exp (2*k*c)-1) := by
  let A := upper B (x-c) x
  have hm := H.upper_meas (x-c) x
  have ha := H.exit_known (x-c) x
  have hb : Known ℱ (first B (x-c) x) (leaves B (x-c) x) Aᶜ := by
    intro t ht
    have he : reached (first B (x-c) x) (leaves B (x-c) x) t ∩ Aᶜ =
        reached (first B (x-c) x) (leaves B (x-c) x) t \
          (reached (first B (x-c) x) (leaves B (x-c) x) t ∩ A) := by
      ext ω
      simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
      tauto
    rw [he]
    exact ((H.exit_stop _ _).visible t ht).diff (ha t ht)
  have h₁ := H.opposite hc.le hx ha (z := x) (Eventually.of_forall fun _ hw => hw) k
  have h₂ := H.opposite hc.le hx hb (z := x-c) (by
    filter_upwards [H.exit_finite (sub_nonpos.mpr hx.2) hx.1] with ω hw
    exact fun hn => (H.at_boundary (sub_nonpos.mpr hx.2) hx.1 hw).resolve_right hn) k
  have h₃ := integral_add_compl hm (H.term_int hc.le k)
  have h₄ := integral_add_compl hm (H.term_int hc.le (-k))
  rw [H.term_mean hc.le] at h₃ h₄
  rw [setIntegral_congr_set (H.over_ae hc hx)]
  have hd : exp (2*k*c)-1 ≠ 0 := sub_ne_zero.mpr (by
    rw [Ne,exp_eq_one_iff]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hk) hc.ne')
  apply (eq_div_iff hd).mpr
  have h₅ := congrArg (fun u => exp (2*k*c)*u) h₂
  rw [← mul_assoc,← exp_add,show 2*k*c + 2*k*(x-c) = 2*k*x by ring] at h₅
  unfold A at h₅
  linarith only [h₅,h₁,congrArg (fun u => exp (2*k*c)*u) h₃,
    congrArg (fun u => exp (2*k*x)*u) h₄]

assert_kernel_only Process.tilted_tail
end TetraStereo.Engine.RingSaddle.Wiener
