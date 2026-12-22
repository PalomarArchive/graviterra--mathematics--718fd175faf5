module

public import TetraStereo.Engine.RingRotorSplitWienerBounded

@[expose] public section

/-!
# Passing the conditional identity to two unbounded stopping times

Before records a pathwise order, including infinite values. The event
used for both truncated stops is the same: the earlier time has arrived
and its observed event holds. No global completeness of the filtration
or of the underlying probability space is required.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {τ σ : Ω → ℝ} {D G E : Set Ω} {T R : ℝ} {M : ℝ → Ω → ℝ}

def Before (τ : Ω → ℝ) (D : Set Ω) (σ : Ω → ℝ) (G : Set Ω) :=
  ∀ t, 0 ≤ t → reached σ G t ⊆ reached τ D t

omit m in
theorem reached_cap (τ : Ω → ℝ) (D : Set Ω) (T t : ℝ) :
    reached (cap τ D T) univ t = if t < T then reached τ D t else univ := by
  ext ω
  by_cases hw : ω ∈ reached τ D T
  · by_cases ht : t < T
    · simp [reached,cap,hw.1,show τ ω ≤ T from hw.2,ht]
    · simp [reached,cap,hw.1,show τ ω ≤ T from hw.2,ht,le_trans hw.2 (le_of_not_gt ht)]
  · have hh : cap τ D T ω = T := ite_eq_right hw
    by_cases ht : t < T
    · have ha : ω ∉ reached τ D t := fun h => hw (reached_mono ht.le h)
      exact iff_of_false (fun h => ht.not_ge (hh ▸ h.2 : T ≤ t)) (by rwa [ite_eq_left ht])
    · rw [ite_eq_right ht]
      simp [reached,hh,le_of_not_gt ht]

theorem Stop.truncated (h : Stop ℱ τ D) (hT : 0 ≤ T) : Stop ℱ (cap τ D T) univ := by
  refine ⟨fun ω _ => (h.cap_mem hT ω).1,?_⟩
  intro t ht
  rw [reached_cap]
  split
  · exact h.visible t ht
  · exact MeasurableSet.univ

theorem Known.at_cap (h : Known ℱ τ D E) (hσ : Stop ℱ σ G) (hord : Before τ D σ G)
    (hT : 0 ≤ T) : Known ℱ (cap σ G T) univ (reached τ D T ∩ E) := by
  intro t ht
  rw [reached_cap]
  split
  · next hlt =>
    have eqn : reached σ G t ∩ (reached τ D T ∩ E) = reached σ G t ∩ (reached τ D t ∩ E) := by
      ext ω
      exact ⟨fun hw => ⟨hw.1,hord t ht hw.1,hw.2.2⟩,
        fun hw => ⟨hw.1,reached_mono hlt.le hw.2.1,hw.2.2⟩⟩
    rw [eqn]
    exact (hσ.visible _ ht).inter (h _ ht)
  · next hge =>
    rw [univ_inter]
    exact ℱ.mono (le_of_not_gt hge) _ (h _ hT)

theorem Known.visible_on_finite (h : Known ℱ τ D E) : MeasurableSet (D ∩ E) := by
  have he : D ∩ E = ⋃ n : ℕ, reached τ D n ∩ E := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun hw => ⟨⌈τ ω⌉₊,⟨hw.1,Nat.le_ceil (τ ω)⟩,hw.2⟩,
      fun ⟨_,hw⟩ => ⟨hw.1.1,hw.2⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => ℱ.le _ _ (h _ (by positivity))

theorem Stop.known_univ (h : Stop ℱ τ D) : Known ℱ τ D univ :=
  fun t ht => by rw [inter_univ]; exact h.visible t ht


theorem Fair.cap_limit [IsFiniteMeasure μ] (H : Fair μ ℱ M) (hσ : Stop ℱ σ G)
    (hE : Known ℱ τ D E) (hD : ∀ᵐ ω ∂μ, ω ∈ D) (hG : ∀ᵐ ω ∂μ, ω ∈ G)
    (hR : 0 < R) (hb : ∀ n : ℕ, ∀ᵐ ω ∂μ, |M (cap σ G n ω) ω| < R) :
    Tendsto (fun n : ℕ => ∫ ω in reached τ D n ∩ E, M (cap σ G n ω) ω ∂μ)
      atTop (𝓝 (∫ ω in E, M (σ ω) ω ∂μ)) := by
  have he (n : ℕ) : MeasurableSet (reached τ D n ∩ E) := ℱ.le _ _ (hE _ (by positivity))
  have hh : E =ᵐ[μ] (D ∩ E : Set Ω) := by
    filter_upwards [hD] with ω hw
    exact ⟨fun h => ⟨hw,h⟩,fun h => h.2⟩
  rw [setIntegral_congr_set hh,← integral_indicator hE.visible_on_finite]
  simp_rw [← integral_indicator (he _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => R) ?_ (integrable_const _) ?_ ?_
  · intro n
    have hm := hσ.sample (show 0 ≤ (n:ℝ) by positivity) H.adapted H.continuous
    exact ((hm.mono (ℱ.le _) le_rfl).indicator (he _)).aestronglyMeasurable
  · intro n
    filter_upwards [hb n] with ω hw
    rw [Real.norm_eq_abs,indicator]
    split
    · exact hw.le
    · rw [abs_zero]; exact hR.le
  · filter_upwards [hD,hG] with ω hw hv
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ ω)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (σ ω))] with n hn hm
    simp [indicator,cap,reached,hw,hv,hn,hm]

theorem Fair.nested [IsFiniteMeasure μ] (H : Fair μ ℱ M) (hτ : Stop ℱ τ D) (hσ : Stop ℱ σ G)
    (hord : Before τ D σ G) (hE : Known ℱ τ D E) (hG : ∀ᵐ ω ∂μ, ω ∈ G)
    (hR : 0 < R) (hb : ∀ n : ℕ, ∀ᵐ ω ∂μ, |M (cap σ G n ω) ω| < R)
    (ha : ∀ n : ℕ, ∀ᵐ ω ∂μ, |M (cap τ D n ω) ω| < R) :
    (∫ ω in E, M (τ ω) ω ∂μ) = ∫ ω in E, M (σ ω) ω ∂μ := by
  have hD : ∀ᵐ ω ∂μ, ω ∈ D := by
    filter_upwards [hG] with ω hw
    exact (hord _ (hσ.nonnegative _ hw) (show ω ∈ _ from ⟨hw,le_refl (σ ω)⟩)).1
  have hl := H.cap_limit hτ hE hD hD hR ha
  have hu := H.cap_limit hσ hE hD hG hR hb
  refine tendsto_nhds_unique (hl.congr' ?_) hu
  filter_upwards with n
  have ht : 0 ≤ (n:ℝ) := by positivity
  exact (H.bounded (hτ.truncated ht) (hE.at_cap hτ (fun _ _ => Subset.rfl) ht)
    ht (fun ω => (hτ.cap_mem ht ω).2) hR (ha n)).trans
      (H.bounded (hσ.truncated ht) (hE.at_cap hσ hord ht)
        ht (fun ω => (hσ.cap_mem ht ω).2) hR (hb n)).symm

assert_kernel_only Fair.nested
end TetraStereo.Engine.RingSaddle.Wiener
