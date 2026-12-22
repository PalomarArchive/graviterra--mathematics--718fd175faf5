module

public import TetraStereo.Engine.RingRotorSplitWiener

@[expose] public section

/-!
# Optional sampling without an integrable path supremum

On a bounded horizon we assume only a bound at the actual stop. On a
deterministic grid retain samples with absolute value at most R. The same
retained integral of the terminal variable agrees exactly, by testing the
martingale on each grid cell. If R exceeds the bound at the true stop,
each continuous path eventually passes this filter. Dominated convergence
uses R on one side and the integrable terminal variable on the other.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {τ : Ω → ℝ} {E : Set Ω} {T R : ℝ} {M : ℝ → Ω → ℝ}

/-- Martingale on nonnegative times, in integrated event form. -/
structure Fair (μ : Measure Ω) (ℱ : Filtration ℝ m) (M : ℝ → Ω → ℝ) : Prop where
  adapted : ∀ t, 0 ≤ t → Measurable[ℱ t] (M t)
  continuous : ∀ ω, Continuous (fun t => M t ω)
  integrable : ∀ t, 0 ≤ t → Integrable (M t) μ
  fair : ∀ s t, 0 ≤ s → s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
    (∫ ω in A, M s ω ∂μ) = ∫ ω in A, M t ω ∂μ

def retained (E : Set Ω) (M : ℝ → Ω → ℝ) (T R : ℝ) (σ : Ω → ℝ) :=
  {ω | ω ∈ E ∧ |M (σ ω) ω| ≤ R}.indicator (fun ω => M (σ ω) ω - M T ω)

theorem Fair.retained_zero (H : Fair μ ℱ M) (T R : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ T) {A : Set Ω} (h : MeasurableSet[ℱ s] A) :
    Integrable (retained A M T R (fun _ => s)) μ ∧
      (∫ ω, retained A M T R (fun _ => s) ω ∂μ) = 0 := by
  have hm : MeasurableSet[ℱ s] {ω | ω ∈ A ∧ |M s ω| ≤ R} := by
    have hs' : Measurable[ℱ s] (M s) := H.adapted s hs
    let : MeasurableSpace Ω := ℱ s
    exact h.inter (measurableSet_le (continuous_abs.measurable.comp hs') measurable_const)
  have ha := ℱ.le s _ hm
  have hi := H.integrable s hs
  have hj := H.integrable T (hs.trans hst)
  refine ⟨(hi.sub hj).indicator ha,?_⟩
  unfold retained
  rw [integral_indicator ha,integral_sub hi.integrableOn hj.integrableOn,
    H.fair _ _ hs hst _ hm,sub_self]

theorem Fair.grid_zero (H : Fair μ ℱ M)
    (hE : Known ℱ τ univ E) (hT : 0 ≤ T) (R : ℝ) (n i : ℕ) (hi : i ≤ n+1) :
    let A := reached τ univ (tick T n i) ∩ E
    let Z := retained A M T R (rounded τ univ T n i)
    Integrable Z μ ∧ (∫ ω, Z ω ∂μ) = 0 := by
  have ht (k : ℕ) (hk : k ≤ n+1) : tick T n k ≤ T :=
    (tick_mono hT n hk).trans_eq (tick_last T n)
  induction i with
  | zero =>
    have hh := H.retained_zero T R (tick_nonneg hT n 0) (ht _ hi)
      (hE _ (tick_nonneg hT n 0))
    simpa only [tick_zero,rounded] using hh
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    let A := reached τ univ (tick T n i) ∩ E
    let C := reached τ univ (tick T n (i+1)) ∩ E
    have hx := tick_mono hT n (Nat.le_succ i)
    have hm : MeasurableSet[ℱ (tick T n (i+1))] (C \ A) := by
      let : MeasurableSpace Ω := ℱ (tick T n (i+1))
      exact (hE _ (tick_nonneg hT n _)).diff (ℱ.mono hx _ (hE _ (tick_nonneg hT n _)))
    obtain ⟨hd,he⟩ := H.retained_zero T R (tick_nonneg hT n _) (ht _ hi) hm
    have eqn : retained C M T R (rounded τ univ T n (i+1)) =
        (fun ω => retained A M T R (rounded τ univ T n i) ω +
          retained (C \ A) M T R (fun _ => tick T n (i+1)) ω) := by
      funext ω
      by_cases hw : ω ∈ reached τ univ (tick T n i)
      · simp [retained,rounded,indicator,A,C,hw,reached_mono hx hw]
      · simp [retained,rounded,indicator,A,C,hw]
        split_ifs <;> grind
    dsimp only
    rw [eqn]
    refine ⟨ha.add hd,?_⟩
    rw [integral_add ha hd,hb,he,add_zero]

theorem Fair.bounded [IsFiniteMeasure μ] (H : Fair μ ℱ M) (hτ : Stop ℱ τ univ)
    (hE : Known ℱ τ univ E) (hT : 0 ≤ T) (hle : ∀ ω, τ ω ≤ T)
    (hR : 0 < R) (hb : ∀ᵐ ω ∂μ, |M (τ ω) ω| < R) :
    (∫ ω in E, M (τ ω) ω ∂μ) = ∫ ω in E, M T ω ∂μ := by
  have hf : reached τ univ T ∩ E = E := by ext ω; simp [reached,hle]
  have hme : MeasurableSet E := hf ▸ ℱ.le T _ (hE T hT)
  have hcap : cap τ univ T = τ := by ext ω; simp [cap,reached,hle]
  have hm := ℱ.le T
  have hm' := (hτ.sample hT H.adapted H.continuous).mono hm le_rfl
  rw [hcap] at hm'
  have hi := Integrable.of_bound hm'.aestronglyMeasurable R (by
    filter_upwards [hb] with ω hw
    exact (Real.norm_eq_abs _).le.trans hw.le)
  let Z := fun n => retained E M T R (rounded τ univ T n (n+1))
  have hz (n : ℕ) : Integrable (Z n) μ ∧ (∫ ω, Z n ω ∂μ) = 0 := by
    have h := H.grid_zero hE hT R n (n+1) le_rfl
    simp only [tick_last,hf] at h
    exact h
  have ht := H.integrable T hT
  have hd : Tendsto (fun n => ∫ ω, Z n ω ∂μ) atTop
      (𝓝 (∫ ω, E.indicator (fun ω => M (τ ω) ω - M T ω) ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => R + |M T ω|)
      (fun n => (hz n).1.1) ((integrable_const R).add ht.abs) ?_ ?_
    · intro n
      filter_upwards with ω
      unfold Z retained
      rw [Real.norm_eq_abs,indicator]
      split
      · next hw => exact (abs_sub _ _).trans (add_le_add hw.2 le_rfl)
      · rw [abs_zero]; positivity
    · filter_upwards [hb] with ω hw
      have hc := hτ.rounded_tendsto hT ω
      rw [hcap] at hc
      have hv := ((H.continuous ω).tendsto _).comp hc
      by_cases he : ω ∈ E
      · rw [indicator_of_mem he]
        apply (hv.sub (tendsto_const_nhds (x := M T ω))).congr'
        filter_upwards [hv.abs.eventually (gt_mem_nhds hw)] with n hn
        symm
        unfold Z retained
        apply indicator_of_mem
        exact ⟨he,hn.le⟩
      · simp [Z,retained,indicator,he]
  simp only [fun n => (hz n).2,integral_indicator hme,integral_sub hi.integrableOn ht.integrableOn] at hd
  exact sub_eq_zero.mp (tendsto_nhds_unique hd tendsto_const_nhds)

assert_kernel_only Fair.bounded
end TetraStereo.Engine.RingSaddle.Wiener
