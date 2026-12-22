module

public import TetraStereo.Engine.RingRotorSplitWienerArrival

@[expose] public section

/-!
# Observability at a range stop

Each stopped variable admits a representative known at deterministic
time t on the event of arrival by t. This form is closed under Borel tests
and needs no choice of a sigma-field completion.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {τ : Ω → ℝ} {D : Set Ω} {X Y : Ω → ℝ} {c d t : ℝ}

def Seen (ℱ : Filtration ℝ m) (τ : Ω → ℝ) (D : Set Ω) (X : Ω → ℝ) :=
  ∀ t, 0 ≤ t → ∃ V : Ω → ℝ, Measurable[ℱ t] V ∧ EqOn V X (reached τ D t)

theorem Seen.known (h : Seen ℱ τ D X) (hτ : Stop ℱ τ D) {A : Set ℝ}
    (ha : MeasurableSet A) : Known ℱ τ D (X ⁻¹' A) := by
  intro t ht
  obtain ⟨V,hm,he⟩ := h _ ht
  have hh : reached τ D t ∩ X ⁻¹' A = reached τ D t ∩ V ⁻¹' A := by
    ext ω
    by_cases hw : ω ∈ reached τ D t
    · simp [hw,he hw]
    · simp [hw]
  rw [hh]
  exact (hτ.visible _ ht).inter (hm ha)

theorem Seen.meas (h : Seen ℱ τ D X) (hτ : Stop ℱ τ D) {x : ℝ}
    (hconst : ∀ ω ∉ D, X ω = x) : Measurable X := by
  intro A ha
  have hm := (h.known hτ ha).visible_on_finite
  by_cases hx : x ∈ A
  · have hset : X ⁻¹' A = (D ∩ X ⁻¹' A) ∪ Dᶜ := by
      ext ω
      by_cases hw : ω ∈ D
      · simp [hw]
      · simp [hw,hconst ω hw,hx]
    rw [hset]
    exact hm.union hτ.meas_done.compl
  · have hset : X ⁻¹' A = D ∩ X ⁻¹' A := by
      ext ω
      by_cases hw : ω ∈ D
      · simp [hw]
      · simp [hw,hconst ω hw,hx]
    exact hset.symm ▸ hm

theorem Seen.mono (h : Seen ℱ τ D X) {σ : Ω → ℝ} {G : Set Ω}
    (ho : Before τ D σ G) : Seen ℱ σ G X := by
  intro t ht
  obtain ⟨V,hm,he⟩ := h _ ht
  exact ⟨V,hm,he.mono (ho _ ht)⟩

theorem Stop.seen (h : Stop ℱ τ D) : Seen ℱ τ D τ :=
  fun _ ht => ⟨_,h.meas_cap ht,fun _ hw => ite_eq_left hw⟩

theorem Process.seen_value (H : Process μ ℱ B) (h : Stop ℱ τ D) :
    Seen ℱ τ D (fun ω => B (τ ω) ω) := by
  intro t ht
  refine ⟨_,h.sample ht H.adapted H.continuous,?_⟩
  intro ω hw
  simp only [cap,ite_eq_left hw]

omit m in
theorem cap_continuous (τ : Ω → ℝ) (D : Set Ω) (ω : Ω) :
    Continuous (fun t => cap τ D t ω) := by
  by_cases hw : ω ∈ D
  · simpa [cap,reached,hw,min_def] using
      (continuous_const.min continuous_id : Continuous (fun t : ℝ => min (τ ω) t))
  · simp only [cap,reached,mem_inter_iff,hw,false_and,ite_false]; exact continuous_id

theorem Process.seen_peak (H : Process μ ℱ B) (h : Stop ℱ τ D) :
    Seen ℱ τ D (fun ω => peak B (τ ω) ω) := by
  intro t ht
  let P := fun s ω => B (cap τ D s ω) ω
  have ha (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable[ℱ t] (P s) :=
    (h.sample hs.1 H.adapted H.continuous).mono (ℱ.mono hs.2) le_rfl
  have hc (ω : Ω) : Continuous (track P ω) :=
    (H.continuous ω).comp (cap_continuous _ _ _)
  refine ⟨peak P t,?_,?_⟩
  · let : MeasurableSpace Ω := ℱ t
    exact peak_measurable ht ha hc
  · intro ω hw
    unfold peak
    congr 1
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hh := cap_le (τ := τ) (D := D) hs.2 ω
      rw [show cap τ D t ω = τ ω from ite_eq_left hw] at hh
      exact ⟨_,⟨(h.cap_mem hs.1 ω).1,hh⟩,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      refine ⟨s,⟨hs.1,hs.2.trans hw.2⟩,?_⟩
      have he : cap τ D s ω = s := by
        unfold cap
        split
        · next h' => exact le_antisymm h'.2 hs.2
        · rfl
      exact congrArg (fun u => B u ω) he


theorem Process.seen_high (H : Process μ ℱ B) (c : ℝ) :
    Seen ℱ (time B c) (arrived B c) (fun ω => Extrema.high (track B ω) c) :=
  H.seen_peak (H.range_stop c)

theorem Process.seen_mark (H : Process μ ℱ B) (c : ℝ) :
    Seen ℱ (time B c) (arrived B c) (fun ω => Extrema.mark (track B ω) c) := by
  intro t ht
  obtain ⟨V,hv,he⟩ := H.seen_value (H.range_stop c) _ ht
  obtain ⟨U,hu,hf⟩ := H.seen_high c _ ht
  refine ⟨fun ω => if V ω = U ω then 1 else 0,?_,?_⟩
  · let : MeasurableSpace Ω := ℱ t
    exact Measurable.ite (measurableSet_eq_fun hv hu) measurable_const measurable_const
  · intro ω hw
    dsimp only
    rw [he hw,hf hw]
    rfl

omit m in
theorem time_off {ω : Ω} (h : ω ∉ arrived B c) : time B c ω = 0 := by
  have he : {t : ℝ | 0 ≤ t ∧ ∃ s ∈ Icc 0 t, c ≤ |track B ω t - track B ω s|} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t ht => h ⟨t,ht⟩
  rw [time,Extrema.hit,he,Real.sInf_empty]

theorem Process.time_meas (H : Process μ ℱ B) (c : ℝ) : Measurable (time B c) :=
  (H.range_stop c).seen.meas (H.range_stop c) (fun _ hw => time_off hw)

theorem Process.value_meas (H : Process μ ℱ B) (c : ℝ) :
    Measurable (fun ω => B (time B c ω) ω) :=
  (H.seen_value (H.range_stop c)).meas (H.range_stop c)
    (fun _ hw => by rw [time_off hw,H.start])

theorem Process.high_meas (H : Process μ ℱ B) (c : ℝ) :
    Measurable (fun ω => Extrema.high (track B ω) c) := by
  refine (H.seen_high c).meas (H.range_stop c) (x := 0) ?_
  intro ω hw
  change peak B (time B c ω) ω = 0
  rw [time_off hw]
  simp [peak,track,H.start]

theorem Process.mark_meas (H : Process μ ℱ B) (c : ℝ) :
    Measurable (fun ω => Extrema.mark (track B ω) c) := by
  exact Measurable.ite (measurableSet_eq_fun (H.value_meas c) (H.high_meas c))
    measurable_const measurable_const

assert_kernel_only Process.seen_mark
assert_kernel_only Process.seen_high
end TetraStereo.Engine.RingSaddle.Wiener
