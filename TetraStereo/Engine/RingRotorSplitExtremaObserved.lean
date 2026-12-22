module

public import TetraStereo.Engine.RingRotorSplitExtremaSlope
public import TetraStereo.Engine.RingRotorSplitSwitchSign

@[expose] public section

/-!
# The record curve and switches as observables
The left derivative recovers every incoming side, including at a switch. Conversely
the integral of the side recovers the record curve, provided the start is fixed.
This is an equality of generated σ-fields for arbitrary families of admissible
paths, without completing either σ-field or imposing a distribution.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace TetraStereo.Engine.RingSaddle.Extrema

variable {Ω : Type*} {c d : ℝ} {F : Ω → ℝ → ℝ}

@[instance_reducible] def observed (X : ℝ → Ω → ℝ) (d : ℝ) : MeasurableSpace Ω :=
  ⨆ x : Ioc 0 d, MeasurableSpace.comap (X x.val) inferInstance

theorem observed_le {m : MeasurableSpace Ω} {X : ℝ → Ω → ℝ} :
    observed X d ≤ m ↔ ∀ x ∈ Ioc 0 d, Measurable[m] (X x) := by
  unfold observed
  rw [iSup_le_iff]
  exact ⟨fun h x hx => measurable_iff_comap_le.mpr (h ⟨x,hx⟩),
    fun h i => measurable_iff_comap_le.mp (h i i.property)⟩

section
variable [MeasurableSpace Ω]

theorem mark_of_high (h : ∀ ω, Path (F ω)) (hc : 0 < c)
    (hm : ∀ x ∈ Ioc 0 c, Measurable fun ω => high (F ω) x) :
    Measurable fun ω => mark (F ω) c := by
  let r (n : ℕ) := (⌊(n:ℝ)*c⌋₊ : ℝ)/n - 1/n
  let g (n : ℕ) (ω : Ω) : ℝ := if r n ∈ Ioc 0 c then
    if high (F ω) c = high (F ω) (r n) then 0 else 1 else 0
  apply measurable_of_tendsto_metrizable (f := g)
  · intro n
    by_cases hn : r n ∈ Ioc 0 c
    · simp only [g, ite_eq_left hn]
      exact Measurable.ite (measurableSet_eq_fun (hm c ⟨hc,le_rfl⟩) (hm _ hn))
        measurable_const measurable_const
    · simp only [g, ite_eq_right hn]
      exact measurable_const
  rw [tendsto_pi_nhds]
  intro ω
  have ht : Tendsto r atTop (𝓝[<] c) := Switch.left_grid hc
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually ((h ω).left_affine hc),ht.eventually (Ioo_mem_nhdsLT hc)]
    with n he hn
  have hi : r n ∈ Ioc 0 c := ⟨hn.1,hn.2.le⟩
  simp only [g,ite_eq_left hi]
  rcases mark_cases (F ω) c with hm|hm
  · rw [hm] at he ⊢
    simp [he]
  · rw [hm] at he ⊢
    rw [ite_eq_right (show high (F ω) c ≠ high (F ω) (r n) by linarith [hn.2])]

private theorem visible_joint (h : ∀ ω, Path (F ω)) (d : ℝ)
    (hm : ∀ x ∈ Ioc 0 d, Measurable fun ω => mark (F ω) x) :
    Measurable (Function.uncurry
      (fun x ω => if x ∈ Ioc 0 d then mark (F ω) x else (-1 : ℝ))) := by
  apply Switch.joint
  · intro x
    by_cases hx : x ∈ Ioc 0 d
    · simp only [ite_eq_left hx]
      exact hm x hx
    · simp only [ite_eq_right hx]
      exact measurable_const
  · intro ω x hx
    by_cases hd : x ≤ d
    · rw [ite_eq_left (show x ∈ Ioc 0 d from ⟨hx,hd⟩)]
      apply ((h ω).mark_left hx).congr'
      filter_upwards [Ioc_mem_nhdsLT hx] with z hz
      exact (ite_eq_left (show z ∈ Ioc 0 d from ⟨hz.1,hz.2.trans hd⟩)).symm
    · have hdx := lt_of_not_ge hd
      rw [ite_eq_right (show x ∉ Ioc 0 d from fun hn => hd hn.2)]
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioc_mem_nhdsLT hdx] with z hz
      exact (ite_eq_right (show z ∉ Ioc 0 d from fun hn => hz.1.not_ge hn.2)).symm
  · intro x hx ω
    exact ite_eq_right fun hn => hx.not_gt hn.1

/-- Integration on a truncated interval only uses observed positive ranges. -/
private theorem gain_visible (h : ∀ ω, Path (F ω)) (hc : 0 < c) (hcd : c ≤ d)
    (hm : ∀ x ∈ Ioc 0 d, Measurable fun ω => mark (F ω) x) :
    Measurable fun ω => high (F ω) d - high (F ω) c := by
  have hi := ((visible_joint h d hm).stronglyMeasurable.integral_prod_left
    (μ := volume.restrict (Ioc c d))).measurable
  convert hi using 1
  ext ω
  rw [← (h ω).integral hc hcd, intervalIntegral.integral_of_le hcd]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx =>
    (ite_eq_left (show x ∈ Ioc 0 d from ⟨hc.trans hx.1,hx.2⟩)).symm

theorem high_of_mark (h : ∀ ω, Path (F ω)) (h0 : ∀ ω, F ω 0 = 0) (hd : 0 < d)
    (hm : ∀ x ∈ Ioc 0 d, Measurable fun ω => mark (F ω) x) :
    Measurable fun ω => high (F ω) d := by
  let r := fun n : ℕ => d / (n.succ : ℝ)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' (n : ℕ) : r n ≤ d := div_le_self hd.le (by norm_cast; omega)
  apply measurable_of_tendsto_metrizable (f := fun n ω => high (F ω) d - high (F ω) (r n))
  · exact fun n => gain_visible h (hr n) (hr' n) hm
  rw [tendsto_pi_nhds]
  intro ω
  have ht : Tendsto r atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun n => high (F ω) (r n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) ht
    · rw [← h0 ω]
      exact (h ω).le_high ⟨le_rfl,(h ω).hit_nonneg _⟩
    · have hlow := (h ω).low_le
        (show (0:ℝ) ∈ Icc 0 (hit (F ω) (r n)) from ⟨le_rfl,(h ω).hit_nonneg _⟩)
      linarith [(h ω).range_eq (hr n).le,h0 ω]
  simpa only [sub_zero] using (tendsto_const_nhds (x := high (F ω) d)).sub hz
end

theorem observed_eq (h : ∀ ω, Path (F ω)) (h0 : ∀ ω, F ω 0 = 0) (d : ℝ) :
    observed (fun x ω => mark (F ω) x) d = observed (fun x ω => high (F ω) x) d := by
  apply le_antisymm
  · let := observed (fun x ω => high (F ω) x) d
    apply observed_le.mpr
    intro c hc
    apply mark_of_high h hc.1
    exact fun x hx => observed_le.mp (le_refl (observed (fun x ω => high (F ω) x) d)) x
      ⟨hx.1,hx.2.trans hc.2⟩
  · let := observed (fun x ω => mark (F ω) x) d
    apply observed_le.mpr
    intro c hc
    apply high_of_mark h h0 hc.1
    exact fun x hx => observed_le.mp (le_refl (observed (fun x ω => mark (F ω) x) d)) x
      ⟨hx.1,hx.2.trans hc.2⟩

assert_kernel_only observed_eq
end TetraStereo.Engine.RingSaddle.Extrema
end
