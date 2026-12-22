module

public import TetraStereo.Engine.RingRotorSplitWienerProcess
public import TetraStereo.Engine.RingRotorSplitExtrema

@[expose] public section

/-!
# First range attainment is a stopping time

The full closed interval is used for the hitting event. A countable dense
set suffices to measure its supremum even at a tangential first contact.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real TopologicalSpace
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {c d t : ℝ}

def track (B : ℝ → Ω → ℝ) (ω : Ω) (s : ℝ) := B s ω

def peak (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) := sSup (track B ω '' Icc 0 t)

def time (B : ℝ → Ω → ℝ) (c : ℝ) (ω : Ω) := Extrema.hit (track B ω) c

def arrived (B : ℝ → Ω → ℝ) (c : ℝ) : Set Ω :=
  {ω | ∃ T, 0 ≤ T ∧ ∃ s ∈ Icc 0 T, c ≤ |B T ω - B s ω|}

theorem peak_measurable (ht : 0 ≤ t)
    (ha : ∀ s ∈ Icc (0:ℝ) t, Measurable (B s))
    (hc : ∀ ω, Continuous (track B ω)) : Measurable (peak B t) := by
  let : Nonempty (Icc (0:ℝ) t) := ⟨⟨0,le_rfl,ht⟩⟩
  let u := denseSeq (Icc (0:ℝ) t)
  have hd : DenseRange u := denseRange_denseSeq _
  have he : peak B t = fun ω => ⨆ n, B (u n) ω := by
    funext ω
    have hb := ((isCompact_Icc : IsCompact (Icc (0:ℝ) t)).image (hc ω)).bddAbove
    have hsub : range (fun n => B (u n) ω) ⊆ track B ω '' Icc 0 t := by
      rintro _ ⟨n,rfl⟩
      exact ⟨_,(u n).property,rfl⟩
    refine le_antisymm (csSup_le ⟨_,0,⟨le_rfl,ht⟩,rfl⟩ ?_) (ciSup_le fun n =>
      le_csSup hb (hsub (mem_range_self n)))
    rintro _ ⟨s,hs,rfl⟩
    exact hd.induction_on (p := fun x => track B ω x ≤ ⨆ n, B (u n) ω) ⟨s,hs⟩
      (isClosed_le ((hc ω).comp continuous_subtypeVal) continuous_const)
      (fun n => le_ciSup (hb.mono hsub) n)
  rw [he]
  exact Measurable.iSup fun n => ha _ (u n).property


omit m in
theorem peak_iff {ω : Ω} (ht : 0 ≤ t) (h : Continuous (track B ω)) :
    c ≤ peak B t ω + peak (-B) t ω ↔
      ∃ u ∈ Icc 0 t, ∃ s ∈ Icc 0 u, c ≤ |B u ω - B s ω| := by
  have hp : Continuous (track (-B) ω) := h.neg
  have h₁ := (isCompact_Icc : IsCompact (Icc (0:ℝ) t)).image h
  have h₂ := (isCompact_Icc : IsCompact (Icc (0:ℝ) t)).image hp
  constructor
  · intro hc
    obtain ⟨u,hu,he⟩ := h₁.sSup_mem ⟨_,0,⟨le_rfl,ht⟩,rfl⟩
    obtain ⟨s,hs,hf⟩ := h₂.sSup_mem ⟨_,0,⟨le_rfl,ht⟩,rfl⟩
    unfold peak at hc
    rw [← he,← hf] at hc
    change c ≤ B u ω + -B s ω at hc
    rw [← sub_eq_add_neg] at hc
    rcases le_total s u with hsu|hus
    · exact ⟨u,hu,s,⟨hs.1,hsu⟩,hc.trans (le_abs_self _)⟩
    · exact ⟨s,hs,u,⟨hu.1,hus⟩,by rw [abs_sub_comm]; exact hc.trans (le_abs_self _)⟩
  · rintro ⟨u,hu,s,hs,hc⟩
    have hh : s ∈ Icc 0 t := ⟨hs.1,hs.2.trans hu.2⟩
    have hplus (v) (hv : v ∈ Icc 0 t) : B v ω ≤ peak B t ω :=
      le_csSup h₁.bddAbove ⟨v,hv,rfl⟩
    have hneg (v) (hv : v ∈ Icc 0 t) : -B v ω ≤ peak (-B) t ω :=
      le_csSup h₂.bddAbove ⟨v,hv,rfl⟩
    refine hc.trans (abs_sub_le_iff.mpr ⟨?_,?_⟩)
    · rw [sub_eq_add_neg]; exact add_le_add (hplus _ hu) (hneg _ hh)
    · rw [sub_eq_add_neg]; exact add_le_add (hplus _ hh) (hneg _ hu)

theorem Process.reached_iff (H : Process μ ℱ B) (c t : ℝ) (ω : Ω) :
    ω ∈ reached (time B c) (arrived B c) t ↔
      ∃ u ∈ Icc 0 t, ∃ s ∈ Icc 0 u, c ≤ |B u ω - B s ω| := by
  constructor
  · exact fun hw => (Extrema.hit_le_iff_of_exists (H.continuous ω) c t hw.1).mp hw.2
  · rintro ⟨u,hu,s,hs,h⟩
    have hw : ω ∈ arrived B c := ⟨u,hu.1,s,hs,h⟩
    exact ⟨hw,(Extrema.hit_le_iff_of_exists (H.continuous ω) c t hw).mpr ⟨u,hu,s,hs,h⟩⟩

theorem Process.range_stop (H : Process μ ℱ B) (c : ℝ) :
    Stop ℱ (time B c) (arrived B c) := by
  refine ⟨fun ω hw => (Extrema.first_of_exists (H.continuous ω) c hw).1.1,?_⟩
  intro t ht
  have he : reached (time B c) (arrived B c) t = {ω | c ≤ peak B t ω + peak (-B) t ω} := by
    ext ω
    exact (H.reached_iff c t ω).trans (peak_iff (B := B) (ω := ω) ht (H.continuous ω)).symm
  have ha (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable[ℱ t] (B s) :=
    (H.adapted _ hs.1).mono (ℱ.mono hs.2) le_rfl
  rw [he]
  have hcont : ∀ ω, Continuous (track B ω) := H.continuous
  let : MeasurableSpace Ω := ℱ t
  have hp := peak_measurable ht ha hcont
  have hn := peak_measurable (B := -B) ht (fun s hs => (ha s hs).neg)
    (fun ω => (hcont ω).neg)
  exact measurableSet_le measurable_const (hp.add hn)

theorem Process.range_before (H : Process μ ℱ B) (hcd : c ≤ d) :
    Before (time B c) (arrived B c) (time B d) (arrived B d) := by
  intro t _ ω hw
  obtain ⟨u,hu,s,hs,h⟩ := (H.reached_iff d t ω).mp hw
  exact (H.reached_iff c t ω).mpr ⟨u,hu,s,hs,hcd.trans h⟩

assert_kernel_only Process.range_stop
end TetraStereo.Engine.RingSaddle.Wiener
