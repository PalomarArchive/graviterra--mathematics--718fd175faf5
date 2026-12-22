module

public import TetraStereo.Engine.RingRotorSplitExitScale

@[expose] public section

/-!
# Almost sure uniform exponent frequencies along a geometric progression

For each fixed multiplier c > 1 there is one probability-one set of schedules
valid simultaneously for every real threshold, every nonnegative damping
parameter and every sequence of horizons beyond the cubic cutoffs.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K v c r : ℝ}

def low (X : ℕ → Ω → ℝ) (c r : ℝ) (ω : Ω) (i : ℕ) : ℝ :=
  if stopped X (scale c i) (r * scale c i) (ticks c i) ω <
      r * scale c i - scale c i then 1 else 0

def reading (a c : ℝ) (x : ℕ → ℝ) (N : ℕ → Option ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  if exponent a (scale c i) x (N i) ≤ z then 1 else 0

theorem Clock.low_limit (H : Clock μ X K v) (hc : 1 < c) (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂μ, Tendsto (average (low X c r ω)) atTop (𝓝 r) := by
  filter_upwards [H.observation hc hr,H.early hc hr,H.ae_bound] with ω ho he hb
  let f := fun i => r - sample X c r i ω
  have hd : Tendsto (fun i => low X c r ω i - f i) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      ((tendsto_const_nhds (x := K)).div_atTop (scale_top hc))
    filter_upwards [he] with i hi
    rw [Real.dist_eq,sub_zero,abs_le]
    let L := scale c i
    let y := stopped X L (r*L) (ticks c i) ω
    have hL : 0 < L := scale_pos hc i
    have hk := H.nonneg
    have hx : y ∈ Icc (r*L-L-K) (r*L+K) := frozen_bound (frac_mem hc hr i) hk hb _
    change y ∉ Ico (r*L-L) (r*L) at hi
    change -(K/L) ≤ (if y < r*L-L then (1:ℝ) else 0) - (r-y/L) ∧
      (if y < r*L-L then (1:ℝ) else 0) - (r-y/L) ≤ K/L
    split
    · constructor <;> field_simp <;> linarith [hx.1]
    · rename_i h
      have : r*L ≤ y := le_of_not_gt (fun hy => hi ⟨le_of_not_gt h,hy⟩)
      constructor <;> field_simp <;> linarith [hx.2]
  have ht := (cesaro hd).add ho
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun n => by
    rw [avg_sub]
    unfold f
    ring)

theorem charge_vanish (a K : ℝ) (hc : 1 < c) :
    Tendsto (fun i => log (charge a K (ticks c i))/scale c i) atTop (𝓝 0) := by
  have hl : Tendsto (fun L => log L / L) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he := ((hl.comp (scale_top hc)).const_mul 3).add
    ((tendsto_const_nhds (x := log (3*envelope a K+1))).div_atTop (scale_top hc))
  rw [mul_zero,add_zero] at he
  refine squeeze_zero (fun i => div_nonneg (log_nonneg (charge_gt _ _ _).le)
    (scale_pos hc i).le) ?_ he
  intro i
  simp only [Function.comp_apply,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (charge_log a K (scale_ge hc i)) (scale_pos hc i).le

theorem ordered_avg {f g : ℕ → ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n, average f n - average g n ≤ d n := by
  let u := fun i => max (f i - g i) 0
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with i hi
    exact (max_eq_right (sub_nonpos.mpr hi)).symm
  refine ⟨average u,cesaro hu,fun n => ?_⟩
  rw [← avg_sub]
  exact avg_le (fun _ => le_max_left ..) n

theorem empirical_squeeze {g : ℝ → ℕ → ℝ} (hg : ∀ x i, g x i ∈ Icc (0:ℝ) 1)
    (hs : ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 → ∃ f : ℕ → ℝ,
      Tendsto (average f) atTop (𝓝 (q:ℝ)) ∧
      (∀ x : ℝ, q < x → ∀ᶠ i in atTop, f i ≤ g x i) ∧
      (∀ x : ℝ, x < q → ∀ᶠ i in atTop, g x i ≤ f i)) (x : ℝ) :
    Tendsto (average (g x)) atTop (𝓝 (clip x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha' : a < 0
    · have ht := cesaro (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
      filter_upwards [ht.eventually (lt_mem_nhds ha')] with n hn
      exact hn.trans_le (avg_le (fun i => (hg x i).1) n)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    have hq₀ := (le_of_not_gt ha').trans hq.le
    have hqx : (q:ℝ) < x :=
      (lt_max_iff.mp (hq'.trans_le (min_le_right ..))).resolve_left (not_lt.mpr hq₀)
    obtain ⟨f,hf,hl,_⟩ := hs q ⟨hq₀,hq'.le.trans (clip_mem x).2⟩
    obtain ⟨d,hd,hfg⟩ := ordered_avg (hl x hqx)
    have ht := hf.sub hd
    rw [sub_zero] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hq)] with n hn
    linarith only [hn,hfg n]
  · intro a ha
    by_cases ha' : 1 < a
    · have ht := cesaro (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
      filter_upwards [ht.eventually (gt_mem_nhds ha')] with n hn
      exact (avg_le (fun i => (hg x i).2) n).trans_lt hn
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    have hq₁ := hq'.le.trans (le_of_not_gt ha')
    have hxq : x < (q:ℝ) :=
      (le_max_right ..).trans_lt ((min_lt_iff.mp hq).resolve_left (not_lt.mpr hq₁))
    obtain ⟨f,hf,_,hu⟩ := hs q ⟨(clip_mem x).1.trans hq.le,hq₁⟩
    obtain ⟨d,hd,hgf⟩ := ordered_avg (hu x hxq)
    have ht := hf.add hd
    rw [add_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hq')] with n hn
    linarith only [hn,hgf n]

/-- The empirical cdf over c, c², ..., c^m tends to the uniform cdf on one
schedule. None selects the infinite record. Horizons can vary with the data. -/
theorem Clock.empirical (H : Clock μ X K v) (hc : 1 < c) :
    ∀ᵐ ω ∂μ, ∀ a : ℝ, 0 ≤ a → ∀ N : ℕ → Option ℕ,
      (∀ᶠ i in atTop, beyond (ticks c i) (N i)) → ∀ x : ℝ,
      Tendsto (average (reading a c (fun j => X j ω) N x)) atTop (𝓝 (clip x)) := by
  let R := {q : ℚ // (q:ℝ) ∈ Icc (0:ℝ) 1}
  have hlow := ae_all_iff.mpr (fun q : R => H.low_limit hc q.property)
  have hearly := ae_all_iff.mpr (fun q : R => H.early hc q.property)
  filter_upwards [H.ae_bound,hlow,hearly] with ω hw hl he
  intro a ha N hn
  apply empirical_squeeze
  · intro x i
    unfold reading
    split <;> simp
  intro q hq
  refine ⟨low X c (q:ℝ) ω,hl ⟨q,hq⟩,?_,?_⟩
  · intro z hz
    have hz' : 0 < 2*(z-q) := by linarith
    filter_upwards [hn,(charge_vanish a K hc).eventually (gt_mem_nhds hz')] with i hi hd
    have hL := scale_pos hc i
    have hd' := (div_lt_iff₀ hL).mp hd
    unfold low reading
    split
    · rename_i ht
      have hh := lower_info ha hL (frac_mem hc hq i).2 hw ht (N i)
      have hj := record_pos ha (scale c i) (fun j => X j ω) hi
      have hm := log_le_log hj hh
      rw [log_mul (zero_lt_one.trans (charge_gt _ _ _)).ne' (exp_pos _).ne', log_exp] at hm
      rw [ite_eq_left (show exponent a (scale c i) (fun j => X j ω) (N i) ≤ z from
        (div_le_iff₀ (by positivity : 0 < 2*scale c i)).mpr (by nlinarith only [hd',hm]))]
    · split <;> simp
  · intro z hz
    have hz' : 0 < 2*(q-z) := by linarith
    filter_upwards [hn,he ⟨q,hq⟩,(charge_vanish a K hc).eventually
      (gt_mem_nhds hz')] with i hi he' hd
    have hL := scale_pos hc i
    have hd' := (div_lt_iff₀ hL).mp hd
    unfold reading low
    by_cases ht : stopped X (scale c i) (q * scale c i) (ticks c i) ω <
        q * scale c i - scale c i
    · rw [ite_eq_left ht]; split <;> simp
    have hu : q * scale c i ≤ stopped X (scale c i) (q * scale c i) (ticks c i) ω :=
      le_of_not_gt (fun hlt => he' ⟨le_of_not_gt ht,hlt⟩)
    have hh := upper_info ha hL hw hi hu
    have hj := record_pos ha (scale c i) (fun j => X j ω) hi
    have hm := log_le_log (exp_pos _) hh
    rw [log_exp,log_mul (zero_lt_one.trans (charge_gt _ _ _)).ne' hj.ne'] at hm
    rw [ite_eq_right ht, ite_eq_right]
    · exact not_le.mpr ((lt_div_iff₀ (by positivity : 0 < 2*scale c i)).mpr
        (by nlinarith only [hm,hd']))

assert_kernel_only Clock.low_limit
assert_kernel_only Clock.empirical
end TetraStereo.Engine.RingSaddle.SplitExit
