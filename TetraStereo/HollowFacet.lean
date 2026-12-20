module

public import TetraStereo.KernelOnly
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A comparison by inscribed pyramids

Normalize all heights by dividing by W / δ. A single inscribed pyramid
of mass at least H W, with apex height H and base at height zero,
suffices. There is no need to differentiate the cap volume, prove
continuity of the areas of parallel slices, or compute a boundary area.
Only the two model polynomials are differentiated.
-/

open MeasureTheory Set Filter Topology

namespace Hollow.Facet

/-- Compare the cap chord with the slab missing from an inscribed pyramid. -/
theorem chord {n : ℕ} {H t g : ℝ} (hn : 0 < n) (hH : 0 < H)
    (cmp : ∀ s ∈ Ioc (0 : ℝ) 1,
      (1 - s + s * g)^n ≤ 1 - H * (1 - (1 - s * t / H)^n)) :
    g ≤ 1 - t := by
  have dl : HasDerivAt (fun s : ℝ => (1 - s + s * g)^n)
      (n * (-1 + g) : ℝ) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_sub 1).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const g)).fun_pow n
  have dr : HasDerivAt (fun s : ℝ => 1 - H * (1 - (1 - s * t / H)^n))
      (-(H * -((n:ℝ) * -(t / H)))) 0 := by
    simpa using ((((((hasDerivAt_id' (0:ℝ)).mul_const t).div_const H).const_sub 1).pow
      n).const_sub 1 |>.const_mul H |>.const_sub 1)
  have hle := le_of_tendsto_of_tendsto dl.tendsto_slope_zero_right
    dr.tendsto_slope_zero_right (by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with s hs h1
      have pos : 0 < s := hs
      simp only [zero_add, sub_zero, zero_mul, add_zero, zero_div, one_pow, sub_self, mul_zero,
        smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (cmp s ⟨pos, le_of_lt h1⟩) le_rfl)
        (inv_nonneg.mpr pos.le))
  have eq : -(H * -((n:ℝ) * -(t / H))) = -(n:ℝ) * t := by field_simp
  rw [eq] at hle
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith

/-- Polynomial antiderivative with the usual Euclidean measure on the interval. -/
theorem cutIntegral (r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioc (0:ℝ) b, ((r:ℝ)+1) * t^r) = b^(r+1) := by
  rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
    integral_pow, zero_pow (Nat.succ_ne_zero r), sub_zero, mul_div_cancel₀ _ (by positivity)]

def weight (r : ℕ) (t : ℝ) : ℝ := ((r:ℝ)+1) * t^r

theorem weight_cont (r : ℕ) : Continuous (weight r) :=
  continuous_const.mul (continuous_id'.pow r)

private theorem weight_deriv (r : ℕ) (t : ℝ) :
    HasDerivAt (fun x => x^(r+1)) (weight r t) t := by
  simpa [weight] using (hasDerivAt_id' t).fun_pow (r+1)

/-- Integer beta integral. -/
theorem beta (n r : ℕ) :
    (∫ t in (0:ℝ)..1, weight r t * (1 - t)^n) =
      (n.factorial:ℝ) * (r+1).factorial / (n+r+1).factorial := by
  induction n generalizing r with
  | zero =>
    simpa [weight, intervalIntegral.integral_of_le zero_le_one,
      Nat.factorial_ne_zero] using cutIntegral r (b := 1) zero_le_one
  | succ n ih =>
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => (1-t)^(n+1)) (u' := fun t =>  -(((n:ℝ)+1)*(1-t)^n))
      (v := fun t => t^(r+1)) (v' := weight r) (a := 0) (b := 1)
      (fun t _ => by
        simpa using (((hasDerivAt_id' t).const_sub 1).fun_pow (n+1)))
      (fun t _ => weight_deriv r t)
      ((continuous_const.mul ((continuous_const.sub continuous_id').pow n)).neg.intervalIntegrable _ _)
      ((weight_cont r).intervalIntegrable _ _)
    simp only [mul_comm ((1 - _ : ℝ) ^ (n+1)), sub_self, zero_pow (Nat.succ_ne_zero _),
      mul_zero, zero_mul, sub_zero, zero_sub] at h
    rw [h]
    have eq (t : ℝ) :
         -(((n:ℝ)+1)*(1-t)^n) * t^(r+1) =
        (-((n:ℝ)+1)/((r:ℝ)+1+1)) * (weight (r+1) t * (1-t)^n) := by
      unfold weight
      push_cast
      field_simp
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul, ih, Nat.factorial_succ n,
      Nat.factorial_succ (r+1), show n.succ+r+1 = n+(r+1)+1 by omega]
    push_cast
    field_simp

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {h : E → ℝ} {H W : ℝ} {n : ℕ}

/-- The closed caps used below. -/
def cap (μ : Measure E) (h : E → ℝ) (t : ℝ) := μ.real {x | t ≤ h x}

/-- A bounded moment formula, derived directly by Fubini. -/
theorem layers (hm : Measurable h)
    (bb : ∀ᵐ x ∂μ, h x ∈ Icc 0 H) (r : ℕ) :
    IntegrableOn (fun t => weight r t * cap μ h t) (Ioc 0 H) ∧
    (∫ x, h x^(r+1) ∂μ) = ∫ t in Ioc 0 H, weight r t * cap μ h t := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 H)
  let f : E → ℝ → ℝ := fun x => (Iic (h x)).indicator (weight r)
  have hint : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hw : Integrable (weight r) ν :=
      (weight_cont r).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    convert (hw.comp_snd μ).indicator
      (measurableSet_le measurable_snd (hm.comp measurable_fst)) using 1
    ext x
    simp [f, Function.uncurry, indicator]
  have eq (t : ℝ) : (∫ x, f x t ∂μ) = weight r t * cap μ h t := by
    have id : (fun x => f x t) = {x | t ≤ h x}.indicator (fun _ => weight r t) := by
      ext x
      simp [f, indicator, mem_Iic]
    rw [id, integral_indicator (measurableSet_le measurable_const hm), setIntegral_const]
    exact mul_comm _ _
  constructor
  · simp_rw [← eq]
    exact hint.integral_prod_right
  · simp_rw [← eq]
    rw [← integral_integral_swap (f := f) hint]
    apply integral_congr_ae
    filter_upwards [bb] with x hx
    unfold f ν
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioc_of_le hx.2]
    exact (cutIntegral r hx.1).symm

/-- Brunn–Minkowski is needed only from the whole body to each cap.
The parameter g is the relative nth root of its mass. -/
def CapChord (n : ℕ) (W H : ℝ) (μ : Measure E) (h : E → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 H, ∃ g : ℝ, 0 ≤ g ∧ cap μ h t = W * g^n ∧
    ∀ s ∈ Ioc (0:ℝ) 1, W * (1 - s + s*g)^n ≤ cap μ h (s*t)

/-- The slab in the inscribed pyramid forces a loss in the cap. -/
def Slab (n : ℕ) (W H : ℝ) (μ : Measure E) (h : E → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 H, cap μ h t ≤ W * (1 - H * (1 - (1 - t / H)^n))

omit [IsFiniteMeasure μ] in
theorem cap_le (hn : 0 < n) (hw : 0 < W) (hH : 0 < H)
    (bm : CapChord n W H μ h) (p : Slab n W H μ h) :
    ∀ t ∈ Ioc 0 H, cap μ h t ≤ W * (1-t)^n := by
  intro t ht
  obtain ⟨g,hg,eq,le⟩ := bm t ht
  rw [eq]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg (chord hn hH ?_) n) hw.le
  intro s hs
  exact le_of_mul_le_mul_left ((le s hs).trans (p (s*t)
    ⟨mul_pos hs.1 ht.1, (mul_le_of_le_one_left ht.1.le hs.2).trans ht.2⟩)) hw

/-- The sharp height estimate at every positive integral moment.
At equality a normalized height of one must be attained if H was the maximum. -/
theorem moment (hn : 0 < n) (hw : 0 < W) (hH : 0 < H) (hm : Measurable h)
    (bb : ∀ᵐ x ∂μ, h x ∈ Icc 0 H)
    (bm : CapChord n W H μ h) (p : Slab n W H μ h) (r : ℕ) :
    let target := (n.factorial:ℝ) * (r+1).factorial / (n+r+1).factorial * W
    (∫ x, h x^(r+1) ∂μ) ≤ target ∧
    ((∫ x, h x^(r+1) ∂μ) = target → H = 1) := by
  have h1 : H ≤ 1 := by
    have le := p H ⟨hH,le_rfl⟩
    rw [div_self hH.ne', sub_self, zero_pow hn.ne', sub_zero, mul_one] at le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (measureReal_nonneg.trans le) hw)
  obtain ⟨hi,eq⟩ := layers hm bb r
  let f := fun t : ℝ => weight r t * (1-t)^n * W
  have cf : Continuous f :=
    ((weight_cont r).mul ((continuous_const.sub continuous_id').pow n)).mul continuous_const
  have ef : (∫ t in (0:ℝ)..1, f t) =
      (n.factorial:ℝ) * (r+1).factorial / (n+r+1).factorial * W := by
    unfold f
    rw [intervalIntegral.integral_mul_const, beta]
  have le : (∫ x, h x^(r+1) ∂μ) ≤ (∫ t in (0:ℝ)..H, f t) := by
    rw [eq, intervalIntegral.integral_of_le hH.le]
    apply integral_mono_ae hi (cf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpos := ht.1
    simpa only [f, mul_assoc, mul_comm W] using mul_le_mul_of_nonneg_left
      (cap_le hn hw hH bm p t ht) (show 0 ≤ weight r t by unfold weight; positivity)
  dsimp
  rw [← ef]
  rcases h1.eq_or_lt with e | lt
  · exact ⟨by simpa [e] using le, fun _ => e⟩
  have pos : (0:ℝ) < ∫ t in H..1, f t := by
    have sub : ∀ t ∈ Icc H 1, 0 ≤ f t := by
      intro t ht
      have hp := hH.trans_le ht.1
      have hq := sub_nonneg.mpr ht.2
      unfold f weight
      positivity
    have fp : 0 < f H := by
      have hq := sub_pos.mpr lt
      unfold f weight
      positivity
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      lt ((continuous_const (y := (0:ℝ))).continuousOn) cf.continuousOn
      (fun t ht => sub t (Ioc_subset_Icc_self ht)) ⟨H, ⟨le_rfl,lt.le⟩,fp⟩
  have lt' : (∫ t in (0:ℝ)..H, f t) < ∫ t in (0:ℝ)..1, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 H)
      (cf.intervalIntegrable H 1)]
    exact lt_add_of_pos_right _ pos
  exact ⟨(le.trans_lt lt').le, fun e => False.elim ((le.trans_lt lt').ne e)⟩
end Hollow.Facet

assert_kernel_only Hollow.Facet.chord
assert_kernel_only Hollow.Facet.cutIntegral
assert_kernel_only Hollow.Facet.beta
assert_kernel_only Hollow.Facet.cap_le
assert_kernel_only Hollow.Facet.moment
#print axioms Hollow.Facet.moment
