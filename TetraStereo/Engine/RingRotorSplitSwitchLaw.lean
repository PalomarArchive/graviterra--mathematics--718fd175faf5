module

public import TetraStereo.Engine.RingRotorSplitSwitchSign

@[expose] public section

/-!
# Conditional switching probabilities at arbitrary deterministic levels

The past may contain more information than the signs. No symmetry hypothesis
is needed. Boundedness at the entrance level forces the unique fair law.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Switch
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Y W : ℝ → Ω → ℝ} {c d : ℝ}

def flip (c d : ℝ) := (1 - (c/d)^2) / 2

def change (Y : ℝ → Ω → ℝ) (c d : ℝ) := {ω | Y c ω ≠ Y d ω}

theorem Signs.change_meas (h : Signs Y) (c d : ℝ) : MeasurableSet (change Y c d) :=
  (measurableSet_eq_fun (h.slice c) (h.slice d)).compl

variable [IsFiniteMeasure μ]

theorem Signs.sign_mass (h : Signs Y) (x : ℝ) {y : ℝ} (hy : y = -1 ∨ y = 1) :
    2 * μ.real {ω | Y x ω = y} = μ.real univ + y * ∫ ω, Y x ω ∂μ := by
  have hm := measurableSet_eq_fun (h.slice x) (measurable_const (a := y))
  have he : (fun ω => 2 * {ω | Y x ω = y}.indicator (1 : Ω → ℝ) ω) =
      fun ω => 1 + y * Y x ω := by
    funext ω
    rcases h.values x ω with hw|hw <;> rcases hy with rfl|rfl <;>
      norm_num [Set.indicator, hw]
  rw [← integral_indicator_one hm, ← integral_const_mul, he,
    integral_add (integrable_const _) ((h.integrable x).const_mul _),
    integral_const_mul,integral_const,smul_eq_mul,mul_one]

theorem Signs.fair (h : Signs Y) (hd : 0 < d)
    (hb : conservation Y W μ) (hi : ∀ x > 0, Integrable (W x) μ)
    (hs : ∀ x y : ℝ, 0 < x → x ≤ y → (∫ ω, W y ω ∂μ) = ∫ ω, W x ω ∂μ)
    {y : ℝ} (hy : y = -1 ∨ y = 1) :
    μ.real {ω | Y d ω = y} = μ.real univ / 2 := by
  have hh : (∫ ω, Y d ω ∂μ) = 0 := by
    have hl : Tendsto (fun x : ℝ => x^2 * μ.real univ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul_const
        (μ.real univ) : Tendsto (fun x : ℝ => x^2 * μ.real univ) (𝓝[>] 0) (𝓝 (0^2 * μ.real univ)))
    have hn : d^2 * (∫ ω, Y d ω ∂μ) = 0 := by
      apply abs_eq_zero.mp
      apply le_antisymm _ (abs_nonneg _)
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hd)]
        with x hx hxd
      rw [h.mean hx hxd hb hi (fun z hz => hs x z hx hz),abs_mul,abs_of_nonneg (sq_nonneg x)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      apply abs_le.mpr
      constructor
      · linarith [h.sign_mass (μ := μ) (y := 1) x (Or.inr rfl),
          measureReal_nonneg (μ := μ) (s := {ω | Y x ω = 1})]
      · linarith [h.sign_mass (μ := μ) (y := -1) x (Or.inl rfl),
          measureReal_nonneg (μ := μ) (s := {ω | Y x ω = -1})]
    exact (mul_eq_zero.mp hn).resolve_left (by positivity)
  have hm := h.sign_mass (μ := μ) d hy
  rw [hh,mul_zero] at hm
  linarith

theorem Signs.one_side (h : Signs Y) (hc : 0 < c) (hd : c ≤ d)
    (hb : conservation Y W μ) (hi : ∀ x > 0, Integrable (W x) μ)
    (hs : ∀ x ≥ c, (∫ ω, W x ω ∂μ) = ∫ ω, W c ω ∂μ)
    {y : ℝ} (hy : y = -1 ∨ y = 1) (he : ∀ᵐ ω ∂μ, Y c ω = y) :
    μ.real (change Y c d) = μ.real univ * flip c d := by
  have hm := h.mean hc hd hb hi hs
  rw [integral_congr_ae he, integral_const, smul_eq_mul] at hm
  have hr := h.sign_mass (μ := μ) (y := -y) d (by rcases hy with rfl|rfl <;> simp)
  have ht : (change Y c d) =ᵐ[μ] {ω | Y d ω = -y} := by
    filter_upwards [he] with ω hw
    change (Y c ω ≠ Y d ω) ↔ (Y d ω = -y)
    rcases hy with rfl|rfl <;> rcases h.values d ω with hv|hv <;> norm_num [hw,hv]
  rw [measureReal_congr ht,flip]
  have hp : 0 < d := hc.trans_le hd
  field_simp
  rcases hy with rfl|rfl
  · linear_combination d^2 * hr + hm
  · linear_combination d^2 * hr - hm

theorem Signs.conditional (h : Signs Y) (hc : 0 < c) (hd : c ≤ d)
    (hb : conservation Y W μ) (hi : ∀ x > 0, Integrable (W x) μ)
    {E : Set Ω} (hE : MeasurableSet E)
    (hs : ∀ y : ℝ, ∀ x ≥ c, (∫ ω in E ∩ {ω | Y c ω = y}, W x ω ∂μ) =
        ∫ ω in E ∩ {ω | Y c ω = y}, W c ω ∂μ) :
    μ.real (E ∩ change Y c d) = μ.real E * flip c d := by
  let A (y : ℝ) := E ∩ {ω | Y c ω = y}
  have hm (y : ℝ) : MeasurableSet (A y) :=
    hE.inter (measurableSet_eq_fun (h.slice c) measurable_const)
  have he (y : ℝ) (hy : y = -1 ∨ y = 1) :
      μ.real (A y ∩ change Y c d) = μ.real (A y) * flip c d := by
    have hr : conservation Y W (μ.restrict (A y)) :=
      fun x z hx hxz => ae_restrict_of_ae (hb x z hx hxz)
    have ht := h.one_side hc hd hr (fun x hx => (hi x hx).restrict) (hs y) hy
      ((ae_restrict_mem (hm y)).mono fun _ hw => hw.2)
    rwa [measureReal_restrict_apply_univ,measureReal_restrict_apply (h.change_meas c d),
      Set.inter_comm] at ht
  have hu : E = A (-1) ∪ A 1 := by
    ext ω
    simp only [A,mem_union,mem_inter_iff,mem_ofPred_eq]
    have := h.values c ω
    tauto
  have hj : Disjoint (A (-1)) (A 1) := by
    refine Set.disjoint_left.mpr ?_
    intro ω hm hn
    have h₁ : Y c ω = -1 := hm.2
    have h₂ : Y c ω = 1 := hn.2
    linarith
  rw [hu,Set.union_inter_distrib_right,measureReal_union (hj.mono inter_subset_left
    inter_subset_left) ((hm 1).inter (h.change_meas c d)),measureReal_union hj (hm 1),
    he _ (Or.inl rfl), he _ (Or.inr rfl), add_mul]

theorem doubled (hc : 0 < c) : flip c (2*c) = 3/8 := by
  unfold flip
  field_simp
  ring

assert_kernel_only Signs.fair
assert_kernel_only Signs.one_side
assert_kernel_only Signs.conditional
assert_kernel_only doubled
end TetraStereo.Engine.RingSaddle.Switch
