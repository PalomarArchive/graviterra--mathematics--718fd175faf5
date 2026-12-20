module

public import TetraStereo.HollowChordPlane
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
# Vertical compression preserves volume

The compact body of nonnegative vertical chord lengths has the same volume
as the original compact convex set. This avoids choosing measurable fibre
endpoints, and allows a second application of Tonelli in the other order.
-/

open Set MeasureTheory

namespace Hollow.Chord

variable {E : Type*} {K : Set (E × ℝ)} {L : ℝ}

/-- Compress the vertical fibres to the nonnegative half-line. -/
def compressed (K : Set (E × ℝ)) : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.1 ∈ level K p.2}

section Topology

variable [TopologicalSpace E] [T2Space E]

theorem compact_compressed (hk : IsCompact K) : IsCompact (compressed K) := by
  let A := {p : (E × ℝ) × (E × ℝ) | p.1.1 = p.2.1 ∧ p.1.2 ≤ p.2.2}
  have ha : IsClosed A :=
    (isClosed_eq continuous_fst.fst continuous_snd.fst).inter
      (isClosed_le continuous_fst.snd continuous_snd.snd)
  let f := fun p : (E × ℝ) × (E × ℝ) => (p.1.1,p.2.2-p.1.2)
  have hf : Continuous f := continuous_fst.fst.prodMk (continuous_snd.snd.sub continuous_fst.snd)
  have he : compressed K = f '' ((K ×ˢ K) ∩ A) := by
    ext ⟨x,t⟩
    constructor
    · rintro ⟨ht,a,ha',hat⟩
      exact ⟨((x,a),(x,a+t)),⟨⟨ha',hat⟩,rfl,le_add_of_nonneg_right ht⟩,
        Prod.ext rfl (add_sub_cancel_left a t)⟩
    · rintro ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,⟨⟨ha',hb⟩,hxy,hab⟩,he⟩
      change x = y at hxy
      subst y
      rw [← he]
      exact ⟨sub_nonneg.mpr hab,a,ha',by simpa [f,add_comm a] using hb⟩
  rw [he]
  exact ((hk.prod hk).inter_right ha).image hf

theorem exists_longest (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ L : ℝ, 0 ≤ L ∧ (level K L).Nonempty ∧ ∀ t : ℝ, (level K t).Nonempty → t ≤ L := by
  obtain ⟨⟨x,a⟩,ha⟩ := hn
  have hne : (compressed K).Nonempty := ⟨(x,0),le_rfl,a,ha,by simpa using ha⟩
  obtain ⟨⟨y,L⟩,⟨hl,hy⟩,hmax⟩ :=
    (compact_compressed hk).exists_isMaxOn hne continuous_snd.continuousOn
  refine ⟨L,hl,⟨y,hy⟩,?_⟩
  rintro t ⟨z,hz⟩
  rcases le_total t 0 with ht|ht
  · exact ht.trans hl
  · exact hmax (show (z,t) ∈ compressed K from ⟨ht,hz⟩)

end Topology

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fibre_volume (hK : Convex ℝ K) (hk : IsCompact K) (x : E) :
    volume (Prod.mk x ⁻¹' K) = volume (Prod.mk x ⁻¹' compressed K) := by
  let F := Prod.mk x ⁻¹' K
  by_cases hn : F.Nonempty
  · have hfc : IsCompact F :=
      (hk.image continuous_snd).of_isClosed_subset
        (hk.isClosed.preimage (continuous_const.prodMk continuous_id))
        (fun a ha => ⟨(x,a),ha,rfl⟩)
    have hcv : Convex ℝ F := by
      intro p hp q hq r s hr hs he
      have hm := hK (show (x,p) ∈ K from hp) (show (x,q) ∈ K from hq) hr hs he
      change (r • x+s • x,r • p+s • q) ∈ K at hm
      rw [← add_smul,he,one_smul] at hm
      exact hm
    have he : F = Icc (sInf F) (sSup F) :=
      Subset.antisymm (fun _ h => ⟨csInf_le hfc.bddBelow h,le_csSup hfc.bddAbove h⟩)
        (hcv.ordConnected.out (hfc.sInf_mem hn) (hfc.sSup_mem hn))
    have hc : Prod.mk x ⁻¹' compressed K = Icc 0 (sSup F - sInf F) := by
      ext t
      constructor
      · rintro ⟨ht,a,ha,hat⟩
        have h₁ : sInf F ≤ a := csInf_le hfc.bddBelow ha
        have h₂ : a+t ≤ sSup F := le_csSup hfc.bddAbove hat
        exact ⟨ht,by linarith⟩
      · rintro ⟨ht,ht'⟩
        refine ⟨ht,sInf F,hfc.sInf_mem hn,?_⟩
        change sInf F + t ∈ F
        exact (Set.ext_iff.mp he (sInf F + t)).mpr ⟨le_add_of_nonneg_right ht,by linarith⟩
    change volume F = _
    rw [hc,congrArg (volume : Set ℝ → _) he,Real.volume_Icc,Real.volume_Icc,sub_zero]
  · have hc : Prod.mk x ⁻¹' compressed K = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro t ⟨_,a,ha,_⟩
      exact hn ⟨a,ha⟩
    change volume F = _
    rw [hc,not_nonempty_iff_eq_empty.mp hn]

variable [MeasureSpace E] [BorelSpace E]

theorem volume_compressed (hK : Convex ℝ K) (hk : IsCompact K) :
    volume K = volume (compressed K) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply hk.measurableSet,
    Measure.prod_apply (compact_compressed hk).measurableSet]
  exact lintegral_congr (fibre_volume hK hk)

variable [IsLocallyFiniteMeasure (volume : Measure E)] [SFinite (volume : Measure E)]

/-- Cavalieri for the sets of bases of chords of length at least t. -/
theorem volume_profile (hK : Convex ℝ K) (hk : IsCompact K) (hl : 0 ≤ L)
    (hmax : ∀ t : ℝ, (level K t).Nonempty → t ≤ L) :
    volume.real K = ∫ t in (0:ℝ)..L, volume.real (level K t) := by
  have hm := (compact_compressed hk).measurableSet
  let F := fun t : ℝ => (fun x : E => (x,t)) ⁻¹' compressed K
  have hf : Measurable (fun t => volume (F t)) := measurable_measure_prodMk_right hm
  have hfin : ∀ t, volume (F t) < ⊤ := by
    intro t
    refine lt_of_le_of_lt (measure_mono ?_)
      (((compact_compressed hk).image continuous_fst).measure_lt_top)
    exact fun x hx => ⟨(x,t),hx,rfl⟩
  have he : (fun t => volume.real (F t)) =
      (Icc 0 L).indicator (fun t => volume.real (level K t)) := by
    funext t
    by_cases ht : t ∈ Icc 0 L
    · have he' : F t = level K t := Set.ext fun _ => and_iff_right ht.1
      rw [he',indicator_of_mem ht]
    · have he' : F t = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨ht',hx⟩
        exact ht ⟨ht',hmax t ⟨x,hx⟩⟩
      rw [he',indicator_of_notMem ht,measureReal_empty]
  rw [measureReal_def,volume_compressed hK hk,Measure.volume_eq_prod,Measure.prod_apply_symm hm,
    ← integral_toReal hf.aemeasurable (Filter.Eventually.of_forall hfin)]
  change (∫ t, volume.real (F t)) = _
  rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hl]

end Hollow.Chord

assert_kernel_only Hollow.Chord.compact_compressed
#print axioms Hollow.Chord.compact_compressed
assert_kernel_only Hollow.Chord.exists_longest
#print axioms Hollow.Chord.exists_longest
assert_kernel_only Hollow.Chord.volume_compressed
#print axioms Hollow.Chord.volume_compressed
assert_kernel_only Hollow.Chord.volume_profile
#print axioms Hollow.Chord.volume_profile

namespace Hollow.Chord

variable {K : Set (ℝ × ℝ)}

/-- The short-chord branch needs neither hollowness nor an attained maximum. -/
theorem short_area (hK : Convex ℝ K) (hk : IsCompact K) (hn : K.Nonempty)
    (hshort : ∀ t : ℝ, (level K t).Nonempty → t ≤ 1) :
    volume.real K ≤ width K 0 := by
  have hs : compressed K ⊆ level K 0 ×ˢ Icc (0:ℝ) 1 := by
    rintro ⟨x,t⟩ ⟨ht,hxt⟩
    refine ⟨?_,ht,hshort t ⟨x,hxt⟩⟩
    obtain ⟨a,ha,_⟩ := hxt
    exact ⟨a,ha,by simpa using ha⟩
  have he : volume.real K = volume.real (compressed K) :=
    congrArg ENNReal.toReal (volume_compressed hK hk)
  rw [he]
  have hc := compact_level hk 0
  refine (measureReal_mono hs (hc.prod isCompact_Icc).measure_lt_top.ne).trans ?_
  have hn' : (level K 0).Nonempty := by rw [level_zero]; exact hn.image _
  have he' : level K 0 = Icc (sInf (level K 0)) (sSup (level K 0)) :=
    Subset.antisymm (fun _ h => ⟨csInf_le hc.bddBelow h,le_csSup hc.bddAbove h⟩)
      ((level_convex hK).ordConnected.out (hc.sInf_mem hn') (hc.sSup_mem hn'))
  change (volume.prod volume).real _ ≤ _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le zero_le_one,sub_zero,mul_one,
    he',Real.volume_real_Icc_of_le (csInf_le hc.bddBelow (hc.sSup_mem hn'))]
  exact le_rfl

/-- The planar area bound holds for the whole indicated range of projections,
without a restriction on the maximum vertical chord length. -/
theorem planar_area (hK : Convex ℝ K) (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hh : Disjoint (grid {x : ℝ | ∃ k : ℤ, x = k}) (interior K))
    (hw : 1 < width K 0) (hw' : width K 0 ≤ 2) :
    volume.real K ≤ (width K 0)^2 / (2*(width K 0-1)) := by
  have hn := hi.mono interior_subset
  obtain ⟨L,hl,⟨x,hx⟩,hmax⟩ := exists_longest hk hn
  rcases lt_or_ge 1 L with h|h
  · rw [volume_profile hK hk hl hmax]
    exact planar_measure_profile hK hk hi hh h hx hw hw'
  · refine (short_area hK hk hn (fun t ht => (hmax t ht).trans h)).trans ?_
    apply (le_div_iff₀ (by linarith : 0 < 2*(width K 0-1))).mpr
    nlinarith [mul_nonneg (zero_le_one.trans hw.le) (sub_nonneg.mpr hw')]

end Hollow.Chord

assert_kernel_only Hollow.Chord.short_area
#print axioms Hollow.Chord.short_area
assert_kernel_only Hollow.Chord.planar_area
#print axioms Hollow.Chord.planar_area
