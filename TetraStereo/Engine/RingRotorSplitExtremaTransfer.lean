module

public import TetraStereo.Engine.RingRotorSplitExtremaField
public import TetraStereo.Engine.RingRotorSplitPoissonBrownian

@[expose] public section

/-!
# Curve data and the recorded sequence on one common event
The terminal sign and the sequence recovered by rational inversion determine
all tail counts, including at a switch itself. This works even if the number
of turns is finite, in which case the recovered sequence is padded with zeros.
The only discarded paths are outside a single common event of probability one,
independent of the terminal level and of the event being tested.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace TetraStereo.Engine.RingSaddle
open Clock

namespace Extrema
variable {f : ℝ → ℝ} {x C : ℝ}

/-- A nonempty gap immediately to the left of any positive range.
Only a fixed left neighborhood of x is used, regardless of the terminal C. -/
theorem Path.left_gap (h : Path f) (hx : 0 < x) :
    ∃ a ∈ Ico 0 x, ∀ y ∈ Ioo a x, ¬Switch f y := by
  obtain ⟨l,hl,he⟩ := h.mark_left_interval hx
  refine ⟨max 0 l,⟨le_max_left _ _,max_lt hx hl⟩,?_⟩
  rintro y ⟨hy,hyx⟩ hs
  obtain ⟨z,hz,hz'⟩ := (hs.2.and (Ioo_mem_nhdsGT hyx)).exists
  have hly := (le_max_right _ _).trans_lt hy
  exact hz ((he _ ⟨hly.trans hz'.1,hz'.2.le⟩).trans (he y ⟨hly,hyx.le⟩).symm)

/-- The weak comparison with x is essential at an actual turn. -/
theorem Path.threshold (h : Path f) (hx : 0 < x) (hxC : x ≤ C)
    (z : Turns.Level C → ℕ)
    (hz : ∀ q, z q = (turns f (Turns.val q) C).ncard) (n : ℕ) :
    n < (turns f x C).ncard ↔ x ≤ Turns.recover C z n := by
  have hc := hx.trans_le hxC
  constructor
  · intro hn
    by_contra! he
    obtain ⟨q,hq,hqx⟩ := exists_rat_btwn he
    let b : Turns.Level C :=
      ⟨q,(Turns.recover_nonneg hc z n).trans_lt hq,hqx.trans_le hxC⟩
    have hsub : turns f x C ⊆ turns f (Turns.val b) C :=
      fun _ hu => ⟨⟨hqx.le.trans hu.1.1,hu.1.2⟩,hu.2⟩
    have hnb : n < z b := by
      rw [hz]
      exact hn.trans_le (ncard_le_ncard hsub (h.turns_finite b.property.1 b.property.2.le))
    exact hq.not_ge (Turns.le_recover hc hnb)
  · intro hle
    by_contra! hle'
    obtain ⟨a,ha,hgap⟩ := h.left_gap hx
    refine ha.2.not_ge (hle.trans (Turns.recover_le hc ha.1 ?_))
    intro q hq
    rw [hz] at hq
    by_contra! hqa
    have hsub : turns f (Turns.val q) C ⊆ turns f x C := by
      rintro y ⟨hy,hs⟩
      refine ⟨⟨?_,hy.2⟩,hs⟩
      exact le_of_not_gt fun hyx => hgap y ⟨hqa.trans_le hy.1,hyx⟩ hs
    exact hq.not_ge ((ncard_le_ncard hsub (h.turns_finite hx hxC)).trans hle')

variable {Ω : Type*} {F : Ω → ℝ → ℝ}

/-- Pair of the signed terminal endpoint and the recovered sequence. -/
def coding (F : Ω → ℝ → ℝ) (C : ℝ) (ω : Ω) : ℝ × (ℕ → ℝ) :=
  (2 * mark (F ω) C - 1, Turns.recover C fun q => (turns (F ω) (Turns.val q) C).ncard)

theorem coding_eq (h : ∀ ω, Path (F ω)) (h0 : ∀ ω, F ω 0 = 0) (hc : 0 < C) :
    observed (fun x ω => high (F ω) x) C =
      MeasurableSpace.comap (coding F C) inferInstance := by
  rw [field_eq h h0 hc]
  apply le_antisymm
  · let := MeasurableSpace.comap (coding F C) inferInstance
    have hm : Measurable (coding F C) := comap_measurable _
    apply markedCounts_le.mpr
    constructor
    · have he : (fun ω => mark (F ω) C) = fun ω => ((coding F C ω).1 + 1)/2 := by
        ext ω
        simp only [coding]
        ring
      rw [he]
      exact (hm.fst.add_const 1).div_const 2
    · intro x hx
      apply measurable_of_Ioi
      intro n
      have he : (fun ω => (turns (F ω) x C).ncard) ⁻¹' Ioi n =
          {ω | x ≤ (coding F C ω).2 n} := by
        ext ω
        exact (h ω).threshold hx.1 hx.2 _ (fun _ => rfl) n
      rw [he]
      exact measurableSet_le measurable_const ((measurable_pi_apply n).comp hm.snd)
  · let := markedCounts F C
    have hm := markedCounts_le.mp (le_refl (markedCounts F C))
    apply Measurable.comap_le
    have hn : Measurable
        (fun ω => fun q : Turns.Level C => (turns (F ω) (Turns.val q) C).ncard) :=
      Measurable.of_eval fun q => hm.2 _ ⟨q.property.1,q.property.2.le⟩
    exact ((measurable_const.mul hm.1).sub measurable_const).prodMk ((Turns.recover_meas _).comp hn)

end Extrema

namespace Wiener
variable {Ω : Type*} {B : ℝ → Ω → ℝ} {C : ℝ}

@[instance_reducible] def curveData (B : ℝ → Ω → ℝ) (C : ℝ) : MeasurableSpace Ω :=
  Extrema.observed (fun x ω => Extrema.high (track B ω) x) C

/-- Equality of trace σ-fields on any set of admissible trajectories. -/
theorem trace_eq {G : Set Ω} (hp : ∀ ω ∈ G, Extrema.Path (track B ω))
    (h0 : ∀ ω, B 0 ω = 0) (hc : 0 < C) :
    MeasurableSpace.comap (Subtype.val : G → Ω) (curveData B C) =
    MeasurableSpace.comap (Subtype.val : G → Ω) (switchData B C) := by
  let F := fun ω : G => track B ω.val
  have h : ∀ ω, Extrema.Path (F ω) := fun ω => hp _ ω.property
  have he : ((fun ω => (orientation B C ω,ranges B C ω)) ∘ (Subtype.val : G → Ω)) =
      Extrema.coding F C := by
    funext ω
    refine Prod.ext rfl ?_
    · change Turns.recover C (Turns.observation (turnsSeen B) C ω.val) = _
      have hh : Turns.observation (turnsSeen B) C ω.val =
          fun q => (Extrema.turns (F ω) (Turns.val q) C).ncard := by
        funext q
        exact Switch.count_eq (Y := orientation B) (ω := ω.val) (h ω) (fun _ _ => rfl)
          q.property.1 q.property.2
      rw [hh]
      rfl
  simp only [curveData,Extrema.observed,switchData,MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp,he]
  exact Extrema.coding_eq h (fun ω => h0 ω.val) hc

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  [IsProbabilityMeasure μ]

theorem Process.common_event (P : Process μ ℱ B) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂μ, ω ∈ G) ∧
      ∀ C > 0, MeasurableSpace.comap (Subtype.val : G → Ω) (curveData B C) =
        MeasurableSpace.comap (Subtype.val : G → Ω) (switchData B C) := by
  obtain ⟨S,hsub,hS,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp P.path)
  refine ⟨Sᶜ,hS.compl,ae_iff.mpr (by simpa using hzero),fun _ hc => trace_eq ?_ P.start hc⟩
  exact fun _ hw => Classical.byContradiction fun hn => hw (hsub hn)

omit [IsProbabilityMeasure μ] in
theorem Process.curve_le_history (P : Process μ ℱ B) (C : ℝ) :
    curveData B C ≤ P.history C := by
  apply Extrema.observed_le.mpr
  intro x hx
  have hm : Measurable[P.history x] (fun ω => Extrema.high (track B ω) x) :=
    fun _ ha => ⟨P.high_meas x ha,(P.seen_high x).known (P.range_stop x) ha⟩
  exact hm.mono (P.history_mono hx.2) le_rfl

omit m in
/-- Every event has a counterpart whose restriction to G agrees exactly. -/
private theorem match_event {G : Set Ω} {A D : MeasurableSpace Ω}
    (h : MeasurableSpace.comap (Subtype.val : G → Ω) A ≤
      MeasurableSpace.comap (Subtype.val : G → Ω) D)
    {E : Set Ω} (he : MeasurableSet[A] E) :
    ∃ F : Set Ω, MeasurableSet[D] F ∧ ∀ ω ∈ G, ω ∈ E ↔ ω ∈ F := by
  obtain ⟨F,hF,heq⟩ := h ((Subtype.val : G → Ω) ⁻¹' E) ⟨E,he,rfl⟩
  exact ⟨F,hF,fun ω hw => (Set.ext_iff.mp heq ⟨ω,hw⟩).symm⟩

/-- Tests of a conditional identity may be posed on either data field. -/
theorem Process.curve_test_iff (P : Process μ ℱ B) (hc : 0 < C) (f g : Ω → ℝ) :
    (∀ A : Set Ω, MeasurableSet[curveData B C] A →
      (∫ ω in A, f ω ∂μ) = ∫ ω in A, g ω ∂μ) ↔
    (∀ A : Set Ω, MeasurableSet[switchData B C] A →
      (∫ ω in A, f ω ∂μ) = ∫ ω in A, g ω ∂μ) := by
  obtain ⟨G,_,hG,h⟩ := P.common_event
  have hs (A D : MeasurableSpace Ω)
      (hl : MeasurableSpace.comap (Subtype.val : G → Ω) D ≤
        MeasurableSpace.comap (Subtype.val : G → Ω) A)
      (ht : ∀ E : Set Ω, MeasurableSet[A] E →
        (∫ ω in E, f ω ∂μ) = ∫ ω in E, g ω ∂μ) :
      ∀ E : Set Ω, MeasurableSet[D] E →
        (∫ ω in E, f ω ∂μ) = ∫ ω in E, g ω ∂μ := by
    intro E he
    obtain ⟨F,hf,hEF⟩ := match_event hl he
    have heq : E =ᵐ[μ] F := hG.mono fun ω hw => (hEF ω hw)
    rw [setIntegral_congr_set heq, setIntegral_congr_set (f := g) heq, ht F hf]
  exact ⟨hs _ _ (h C hc).ge,hs _ _ (h C hc).le⟩

end Wiener

assert_kernel_only Wiener.Process.curve_le_history
assert_kernel_only Wiener.Process.curve_test_iff
assert_kernel_only Extrema.Path.threshold
assert_kernel_only Extrema.coding_eq
assert_kernel_only Wiener.Process.common_event
end TetraStereo.Engine.RingSaddle
end
