module

public import TetraStereo.KernelOnly
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# First attainment of a continuous path's range
The first range time is defined by a pair witness. This also gives a stopping event
on the paths which actually reach the requested range. No strict growth hypothesis
is imposed on the physical clock.
-/

noncomputable section
open Set Filter Topology

namespace TetraStereo.Engine.RingSaddle.Extrema

structure Path (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  large : ∀ c : ℝ, ∃ t : ℝ, 0 ≤ t ∧ c ≤ |f t - f 0|

def hit (f : ℝ → ℝ) (c : ℝ) :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ s ∈ Icc 0 t, c ≤ |f t - f s|}

def high (f : ℝ → ℝ) (c : ℝ) := sSup (f '' Icc 0 (hit f c))
def low (f : ℝ → ℝ) (c : ℝ) := - high (-f) c
def mark (f : ℝ → ℝ) (c : ℝ) : ℝ := if f (hit f c) = high f c then 1 else 0

theorem mark_cases (f : ℝ → ℝ) (c : ℝ) : mark f c = 0 ∨ mark f c = 1 := by
  unfold mark
  split <;> simp

variable {f : ℝ → ℝ} {c d : ℝ}

theorem hit_neg (f : ℝ → ℝ) (c : ℝ) : hit (-f) c = hit f c := by
  unfold hit
  simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]

theorem Path.neg (h : Path f) : Path (-f) := by
  refine ⟨h.cont.neg, fun c => ?_⟩
  obtain ⟨t,ht,he⟩ := h.large c
  exact ⟨t,ht,by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using he⟩

theorem first_of_exists (hf : Continuous f) (c : ℝ)
    (hne : ∃ T, 0 ≤ T ∧ ∃ s ∈ Icc 0 T, c ≤ |f T - f s|) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ s ∈ Icc 0 t, c ≤ |f t - f s|} (hit f c) := by
  obtain ⟨T,hT,s,hs,he⟩ := hne
  let K := (Icc 0 T ×ˢ Icc 0 T) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} ∩
    {p : ℝ × ℝ | c ≤ |f p.2 - f p.1|}
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)).inter_right
      (isClosed_le continuous_const ((hf.comp continuous_snd).sub (hf.comp continuous_fst)).abs)
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn
    ⟨(s,T),⟨⟨hs,⟨hT,le_rfl⟩⟩,hs.2⟩,he⟩ continuous_snd.continuousOn
  have hl : IsLeast {t : ℝ | 0 ≤ t ∧ ∃ s ∈ Icc 0 t, c ≤ |f t - f s|} p.2 := by
    refine ⟨⟨hp.1.1.2.1,p.1,⟨hp.1.1.1.1,hp.1.2⟩,hp.2⟩,?_⟩
    rintro u ⟨hu,v,hv,hvu⟩
    rcases le_total T u with htu|hut
    · exact hp.1.1.2.2.trans htu
    · exact hmin (show (v,u) ∈ K from
        ⟨⟨⟨⟨hv.1,hv.2.trans hut⟩,⟨hu,hut⟩⟩,hv.2⟩,hvu⟩)
  unfold hit
  rw [hl.csInf_eq]
  exact hl

theorem hit_le_iff_of_exists (hf : Continuous f) (c t : ℝ)
    (hne : ∃ T, 0 ≤ T ∧ ∃ s ∈ Icc 0 T, c ≤ |f T - f s|) :
    hit f c ≤ t ↔ ∃ u ∈ Icc 0 t, ∃ s ∈ Icc 0 u, c ≤ |f u - f s| := by
  have hh := first_of_exists hf c hne
  constructor
  · exact fun ht => ⟨_,⟨hh.1.1,ht⟩,hh.1.2⟩
  · rintro ⟨u,hu,h⟩
    have hx : hit f c ≤ u := hh.2 ⟨hu.1,h⟩
    exact hx.trans hu.2

namespace Path

theorem attained (h : Path f) (c : ℝ) :
    ∃ T, 0 ≤ T ∧ ∃ s ∈ Icc 0 T, c ≤ |f T - f s| := by
  obtain ⟨t,ht,he⟩ := h.large c
  exact ⟨t,ht,0,⟨le_rfl,ht⟩,he⟩

theorem first (h : Path f) (c : ℝ) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ s ∈ Icc 0 t, c ≤ |f t - f s|} (hit f c) :=
  first_of_exists h.cont c (h.attained c)

theorem hit_nonneg (h : Path f) (c : ℝ) : 0 ≤ hit f c := (h.first c).1.1

theorem hit_le_iff (h : Path f) (c t : ℝ) :
    hit f c ≤ t ↔ ∃ u ∈ Icc 0 t, ∃ s ∈ Icc 0 u, c ≤ |f u - f s| :=
  hit_le_iff_of_exists h.cont c t (h.attained c)

theorem hit_mono (h : Path f) : Monotone (hit f) := by
  intro a b hab
  obtain ⟨s,hs,he⟩ := (h.first b).1.2
  exact (h.first a).2 ⟨h.hit_nonneg b,s,hs,hab.trans he⟩

theorem strict_before (h : Path f) {u s : ℝ} (hu : u < hit f c) (hs : s ∈ Icc 0 u) :
    |f u - f s| < c :=
  lt_of_not_ge fun hcu => hu.not_ge ((h.first c).2 ⟨hs.1.trans hs.2,s,hs,hcu⟩)

private theorem diam_aux (h : Path f) (hc : 0 ≤ c)
    {u s : ℝ} (hu : u ≤ hit f c) (hs : s ∈ Icc 0 u) : |f u - f s| ≤ c := by
  by_contra! hlt
  have hg : Continuous (fun x => |f x - f s|) := (h.cont.sub continuous_const).abs
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hs.2 hg.continuousOn
    (show c ∈ Icc |f s - f s| |f u - f s| from ⟨by simpa using hc,hlt.le⟩)
  have hne : v ≠ u := by
    rintro rfl
    exact hlt.ne' he
  exact (h.strict_before ((lt_of_le_of_ne hv.2 hne).trans_le hu) ⟨hs.1,hv.1⟩).ne he

theorem diam (h : Path f) (hc : 0 ≤ c) {u s : ℝ}
    (hu : u ∈ Icc 0 (hit f c)) (hs : s ∈ Icc 0 (hit f c)) : |f u - f s| ≤ c := by
  rcases le_total s u with hsu|hus
  · exact h.diam_aux hc hu.2 ⟨hs.1,hsu⟩
  · rw [abs_sub_comm]
    exact h.diam_aux hc hs.2 ⟨hu.1,hus⟩

theorem high_attained (h : Path f) (c : ℝ) : ∃ s ∈ Icc 0 (hit f c), f s = high f c :=
  (isCompact_Icc.image h.cont).sSup_mem ⟨f 0,0,⟨le_rfl,h.hit_nonneg c⟩,rfl⟩

theorem low_attained (h : Path f) (c : ℝ) : ∃ s ∈ Icc 0 (hit f c), f s = low f c := by
  obtain ⟨s,hs,he⟩ := h.neg.high_attained c
  rw [hit_neg] at hs
  exact ⟨s,hs,by simp only [low, ← he, Pi.neg_apply, neg_neg]⟩

theorem le_high (h : Path f) {t : ℝ} (ht : t ∈ Icc 0 (hit f c)) : f t ≤ high f c :=
  le_csSup (isCompact_Icc.image h.cont).bddAbove ⟨t,ht,rfl⟩

theorem low_le (h : Path f) {t : ℝ} (ht : t ∈ Icc 0 (hit f c)) : low f c ≤ f t := by
  rw [low, neg_le]
  exact h.neg.le_high (by rw [hit_neg]; exact ht)

theorem high_mono (h : Path f) : Monotone (high f) := by
  intro a b hab
  obtain ⟨t,ht,he⟩ := h.high_attained a
  rw [← he]
  exact h.le_high ⟨ht.1,ht.2.trans (h.hit_mono hab)⟩

theorem low_anti (h : Path f) : Antitone (low f) :=
  fun _ _ hab => neg_le_neg (h.neg.high_mono hab)

theorem range_eq (h : Path f) (hc : 0 ≤ c) : high f c - low f c = c := by
  obtain ⟨u,hu,heu⟩ := h.high_attained c
  obtain ⟨v,hv,hev⟩ := h.low_attained c
  obtain ⟨s,hs,he⟩ := (h.first c).1.2
  have ht : hit f c ∈ Icc 0 (hit f c) := ⟨h.hit_nonneg c,le_rfl⟩
  apply le_antisymm
  · rw [← heu, ← hev]
    exact (le_abs_self _).trans (h.diam hc hu hv)
  · exact he.trans (abs_sub_le_iff.mpr
      ⟨sub_le_sub (h.le_high ht) (h.low_le hs), sub_le_sub (h.le_high hs) (h.low_le ht)⟩)

theorem extreme (h : Path f) (hc : 0 ≤ c) :
    f (hit f c) = high f c ∨ f (hit f c) = low f c := by
  obtain ⟨s,hs,he⟩ := (h.first c).1.2
  have ht : hit f c ∈ Icc 0 (hit f c) := ⟨h.hit_nonneg c,le_rfl⟩
  rcases le_total (f s) (f (hit f c)) with hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at he
    left
    linarith [h.range_eq hc, h.le_high ht, h.low_le hs]
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at he
    right
    linarith [h.range_eq hc, h.low_le ht, h.le_high hs]

theorem endpoint (h : Path f) (hc : 0 < c) :
    f (hit f c) = high f c - c * (1 - mark f c) := by
  unfold mark
  split
  · simp_all
  · rename_i he
    linarith [(h.extreme hc.le).resolve_left he,h.range_eq hc.le]

theorem mark_neg (h : Path f) (hc : 0 < c) : mark (-f) c = 1 - mark f c := by
  have ha := h.neg.endpoint hc
  rw [Pi.neg_apply, hit_neg] at ha
  have hb := h.range_eq hc.le
  unfold low at hb
  apply mul_left_cancel₀ hc.ne'
  linarith [h.endpoint hc]

theorem hit_strict (h : Path f) (hc : 0 ≤ c) (hd : c < d) : hit f c < hit f d := by
  obtain ⟨s,hs,he⟩ := (h.first d).1.2
  by_contra! hh
  exact hd.not_ge (he.trans (h.diam_aux hc hh hs))

/-- Delays can occur immediately *after* first attainment. They cannot appear from
the left, since the range of the shorter compact time interval would then be too small. -/
theorem hit_left (h : Path f) (hc : 0 < c) :
    Tendsto (hit f) (𝓝[<] c) (𝓝 (hit f c)) := by
  let S := hit f '' Iio c
  let l := sSup S
  have hub : ∀ y ∈ S, y ≤ hit f c := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.hit_mono (le_of_lt hx)
  have hle : ∀ x < c, hit f x ≤ l :=
    fun x hx => le_csSup ⟨hit f c,fun _ hy => hub _ hy⟩ ⟨x,hx,rfl⟩
  have hl : l = hit f c := by
    refine le_antisymm (csSup_le (show S.Nonempty from ⟨_,0,hc,rfl⟩) hub) ?_
    by_contra! hh
    have h0 : 0 ≤ l := (h.hit_nonneg 0).trans (hle 0 hc)
    let K := Icc 0 l ×ˢ Icc 0 l
    have hg : Continuous (fun p : ℝ × ℝ => |f p.1 - f p.2|) :=
      ((h.cont.comp continuous_fst).sub (h.cont.comp continuous_snd)).abs
    obtain ⟨p,hp,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (show K.Nonempty from ⟨(0,0),⟨le_rfl,h0⟩,⟨le_rfl,h0⟩⟩) hg.continuousOn
    have hlt : |f p.1 - f p.2| < c := by
      rcases le_total p.2 p.1 with h21|h12
      · exact h.strict_before (hp.1.2.trans_lt hh) ⟨hp.2.1,h21⟩
      · rw [abs_sub_comm]
        exact h.strict_before (hp.2.2.trans_lt hh) ⟨hp.1.1,h12⟩
    obtain ⟨a,ha,hac⟩ := exists_between hlt
    obtain ⟨s,hs,he⟩ := (h.first a).1.2
    have hmax : |f (hit f a) - f s| ≤ |f p.1 - f p.2| :=
      hm (show (hit f a,s) ∈ K from
        ⟨⟨h.hit_nonneg a,hle a hac⟩,⟨hs.1,hs.2.trans (hle a hac)⟩⟩)
    exact ha.not_ge (he.trans hmax)
  have ht : Tendsto (hit f) (𝓝[<] c) (𝓝 l) := h.hit_mono.tendsto_nhdsLT c
  rw [hl] at ht
  exact ht

assert_kernel_only hit_le_iff_of_exists
assert_kernel_only range_eq
assert_kernel_only endpoint
assert_kernel_only hit_left

end Path
end TetraStereo.Engine.RingSaddle.Extrema
