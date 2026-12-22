module

public import TetraStereo.Engine.RingRotorSplitExitJoint
public import TetraStereo.Engine.RingRotorSplitExitIID

@[expose] public section

/-!
# Two-scale convergence for a common horizon

The proof obtains a common bound on the whole unit square. The finite
record need only be superquadratic in the smaller log precision.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace TetraStereo.Engine.RingSaddle.SplitExit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K v a c x y : ℝ}
  {n : ℝ → ℕ} {N : ℝ → Option ℕ}

theorem budget_zero (hk : 0 ≤ K) (hv : 0 < v) (hc : 0 < c) (a : ℝ)
    (hu : ∀ᶠ L in atTop, n L ≤ ⌈L^3⌉₊)
    (ht : Tendsto (fun L => (n L : ℝ)/L^2) atTop atTop) :
    Tendsto (fun L => budget a K v (c*L) (n L)) atTop (𝓝 0) := by
  have hl : Tendsto (fun L => log L / L) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hq := (((hl.const_mul 3).add ((tendsto_const_nhds
    (x := log (3*envelope a K + 1) + K)).div_atTop tendsto_id)).div_const c).add
    ((tendsto_const_nhds (x := (c+K)^2/v)).div_atTop ht)
  simp only [mul_zero,add_zero,zero_div,id_eq] at hq
  apply squeeze_zero' _ _ hq
  · filter_upwards [eventually_gt_atTop 0] with L hL
    unfold budget residual
    have := log_nonneg (charge_gt a K (n L)).le
    positivity
  filter_upwards [hu,eventually_ge_atTop 1,ht.eventually (eventually_gt_atTop 0)] with L hn hL hn'
  have hp := zero_lt_one.trans_le hL
  have hm : 0 < (n L:ℝ) := by by_contra! h; exact hn'.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  have h₁ : charge a K (n L) ≤ charge a K ⌈L^3⌉₊ := by
    unfold charge
    have hnn : (n L : ℝ) ≤ (⌈L^3⌉₊:ℝ) := by exact_mod_cast hn
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add hnn le_rfl)
      (zero_le_one.trans (envelope_one _ _))) le_rfl
  have h₂ := (log_le_log (zero_lt_one.trans (charge_gt _ _ _)) h₁).trans (charge_log a K hL)
  unfold budget
  apply add_le_add
  · refine (div_le_div_of_nonneg_right (add_le_add h₂ le_rfl) (mul_pos hc hp).le).trans ?_
    exact le_of_eq (by field_simp; ring)
  · have h₃ : (c*L+K)^2 ≤ ((c+K)*L)^2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    unfold residual
    refine (div_le_div_of_nonneg_right h₃ (mul_pos hm hv).le).trans ?_
    exact le_of_eq (by field_simp)

theorem Clock.two_scales (H : Clock μ X K v) (ha : 0 ≤ a) (hc : 1 < c)
    (hu : ∀ᶠ L in atTop, n L ≤ ⌈L^3⌉₊)
    (ht : Tendsto (fun L => (n L : ℝ)/L^2) atTop atTop)
    (hb : ∀ᶠ L in atTop, beyond (n L) (N L))
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => joint μ X a L (c*L) (N L) x y) atTop (𝓝 (survival c x y)) := by
  have h₁ := budget_zero H.nonneg H.nondegenerate zero_lt_one a hu ht
  simp only [one_mul] at h₁
  have h₂ := budget_zero H.nonneg H.nondegenerate (zero_lt_one.trans hc) a hu ht
  have hw := (h₁.const_mul 7).add (h₂.const_mul 15)
  rw [mul_zero,mul_zero,add_zero] at hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hw
  filter_upwards [hb,eventually_gt_atTop 0,eventually_ge_atTop K,
    ht.eventually (eventually_gt_atTop 0)] with L hi hL hK hn
  rw [Real.dist_eq]
  have hn' : 0 < (n L:ℝ) := by by_contra! h; exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  exact H.two_bound ha hc hL hK hx hy (by exact_mod_cast hn') hi

theorem cube_top :
    Tendsto (fun L : ℝ => (⌈L^3⌉₊:ℝ)/L^2) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [id_eq,le_div_iff₀ (by positivity : 0 < L^2)]
  exact (show L*L^2 = L^3 by ring).le.trans (Nat.le_ceil _)

theorem Clock.two_infinite (H : Clock μ X K v) (ha : 0 ≤ a) (hc : 1 < c)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => joint μ X a L (c*L) none x y) atTop (𝓝 (survival c x y)) :=
  H.two_scales ha hc (n := fun L => ⌈L^3⌉₊) (N := fun _ => none)
    (Eventually.of_forall fun _ => le_rfl) cube_top
    (Eventually.of_forall fun _ => trivial) hx hy

theorem Clock.two_finite (H : Clock μ X K v) (ha : 0 ≤ a) (hc : 1 < c)
    {m : ℝ → ℕ} (hm : Tendsto (fun L => (m L:ℝ)/L^2) atTop atTop)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => joint μ X a L (c*L) (some (m L)) x y) atTop
      (𝓝 (survival c x y)) := by
  let k := fun L : ℝ => min (⌈L^3⌉₊) (m L - 1)
  have hp : ∀ᶠ L in atTop, 0 < m L := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with L hL
    have : 0 < (m L:ℝ) := by by_contra! h; exact hL.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
    exact_mod_cast this
  have ht : Tendsto (fun L => (k L:ℝ)/L^2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hp,eventually_ge_atTop 1,hm.eventually (eventually_ge_atTop (b+1)),
      cube_top.eventually (eventually_ge_atTop b)] with L hL hl h₁ h₂
    have hs : 1 ≤ L^2 := one_le_pow₀ hl
    have hsq := zero_lt_one.trans_le hs
    rw [le_div_iff₀ hsq] at h₁ h₂ ⊢
    unfold k
    rw [Nat.cast_min,Nat.cast_sub (by omega),Nat.cast_one]
    exact le_min h₂ (by linarith)
  apply H.two_scales ha hc (n := k) (N := fun L => some (m L))
    (Eventually.of_forall fun _ => min_le_left ..) ht _ hx hy
  filter_upwards [hp] with L hL
  exact lt_of_le_of_lt (min_le_right _ (m L - 1)) (by omega : m L - 1 < m L)

assert_kernel_only Clock.two_scales
assert_kernel_only Clock.two_infinite
assert_kernel_only Clock.two_finite
end TetraStereo.Engine.RingSaddle.SplitExit
