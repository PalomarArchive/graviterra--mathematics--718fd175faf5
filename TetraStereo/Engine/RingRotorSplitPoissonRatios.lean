module

public import TetraStereo.Engine.RingRotorSplitPoissonActual

@[expose] public section

/-!
# Successive turn ratios and deterministic cutoffs

The entire vector of successive ratios has product uniform law. Any
restart path avoids any prescribed level with probability one.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Clock
open Turns

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {C : ℝ} {r : Ω → Path}

theorem Restart.avoids (h : Restart μ G C r) (hc : 0 < C) (y : ℝ) :
    ∀ᵐ ω ∂μ, y ∉ range (r ω) := by
  have hh (i : ℕ) : ∀ᵐ ω ∂μ, r ω i ≠ y := by
    let p (x : Path) : Prop := x i ≠ y
    have hp : MeasurableSet {x | p x} :=
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
    have hs : MeasurableSet {w | p (grow C r w)} := hp.preimage h.image
    change ∀ᵐ ω ∂μ, p (r ω)
    rw [← ae_map_iff h.orig.aemeasurable hp,show μ.map r = _ from h.law,
      ae_map_iff h.image.aemeasurable hp,restartMeasure,
      Measure.ae_prod_iff_ae_ae (p := fun w => p (grow C r w)) hs,
      Measure.ae_ae_comm (p := fun u ω => p (grow C r (u,ω))) hs]
    filter_upwards [h.valid hc] with ω hω
    have he : 0 < prepend C (r ω) i := by
      cases i with
      | zero => exact hc
      | succ j => exact hω.positive j
    filter_upwards [(volume.restrict (Ioc (0:ℝ) 1)).ae_ne (y / prepend C (r ω) i)]
      with u hu
    exact fun h => hu ((eq_div_iff he.ne').mpr h)
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  rintro ⟨i,hi⟩
  exact hω i hi

namespace Turns

def ratios (C : ℝ) (x : Path) (n : ℕ) := x n / prepend C x n

@[fun_prop] theorem ratios_meas (C : ℝ) : Measurable (ratios C) := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact (measurable_pi_apply 0).div measurable_const
  · exact (measurable_pi_apply (i+1)).div (measurable_pi_apply i)

theorem ratios_product (hc : 0 < C) (w : Path) (hw : Valid C (product C w)) :
    ratios C (product C w) = w := by
  funext i
  cases i with
  | zero => simp [ratios,product,prepend,hc.ne']
  | succ i =>
    change product C w (i+1) / product C w i = w (i+1)
    rw [div_eq_iff (hw.positive i).ne']
    simp only [product,Finset.prod_range_succ]
    ring

theorem Process.ratio_law {H : ℝ → MeasurableSpace Ω} {N : ℝ → ℝ → Ω → ℕ}
    (h : Process μ H N) (hc : 0 < C) :
    μ.map (ratios C ∘ sequence N C) = iid := by
  rw [← Measure.map_map (ratios_meas C) (h.sequence_orig hc),
    h.sequence_law hc, Measure.map_map (ratios_meas C) (product_meas C)]
  calc
    _ = iid.map id := Measure.map_congr (((product_restart C).valid hc).mono
      fun w hw => ratios_product hc w hw)
    _ = _ := Measure.map_id

end Turns
assert_kernel_only Restart.avoids
assert_kernel_only Turns.ratios_meas
assert_kernel_only Turns.ratios_product
assert_kernel_only Turns.Process.ratio_law
end TetraStereo.Engine.RingSaddle.Clock
end
