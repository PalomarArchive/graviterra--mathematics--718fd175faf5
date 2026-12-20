module

public import TetraStereo.HollowChordCover
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# A direct planar estimate by clipping the support line

For the widths q(t) of the chord levels, hollowness gives q(1) ≤ 1.
Bound the profile by the minimum of q(0) and a support line through (1,1).
Clipping at q(0) avoids the need to suppose the maximum chord is at least two.
-/

open Set MeasureTheory

namespace Hollow.Chord

theorem support {q : ℝ → ℝ} {L : ℝ} (hl : 1 < L)
    (hone : q 1 ≤ 1)
    (h : ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ioc (1:ℝ) L,
      (b-1)*q a + (1-a)*q b ≤ b-a) :
    ∃ c : ℝ, q 0 - 1 ≤ c ∧ ∀ t ∈ Icc (0:ℝ) L, q t ≤ 1+c-c*t := by
  let S := (fun a : ℝ => (q a-1)/(1-a)) '' Ico (0:ℝ) 1
  have h0 : q 0 - 1 ∈ S := ⟨0,⟨le_rfl,zero_lt_one⟩,by simp⟩
  have hi : ∀ b ∈ Ioc (1:ℝ) L, (1-q b)/(b-1) ∈ upperBounds S := by
    rintro b hb _ ⟨a,ha,rfl⟩
    rw [div_le_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.1)]
    linarith only [h a ha b hb]
  have hb : BddAbove S := ⟨_,hi L ⟨hl,le_rfl⟩⟩
  refine ⟨sSup S,le_csSup hb h0,fun t ht => ?_⟩
  rcases lt_trichotomy t 1 with he|he|he
  · have ht' : (q t-1)/(1-t) ∈ S := ⟨t,⟨ht.1,he⟩,rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr he)).mp (le_csSup hb ht')]
  · subst t
    linarith
  · linarith only [(le_div_iff₀ (sub_pos.mpr he)).mp
      (csSup_le ⟨_,h0⟩ (hi t ⟨he,ht.2⟩))]

/-- The clipped tangent bound for an antitone chord profile. -/
theorem clipped {q : ℝ → ℝ} {L : ℝ} (hl : 1 < L)
    (hw : 1 < q 0) (hw' : q 0 ≤ 2) (hone : q 1 ≤ 1)
    (hm : AntitoneOn q (Icc 0 L))
    (h : ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ioc (1:ℝ) L,
      (b-1)*q a + (1-a)*q b ≤ b-a) :
    (∫ t in (0:ℝ)..L, q t) ≤ (q 0)^2 / (2*(q 0 - 1)) := by
  obtain ⟨c,hc,hline⟩ := support hl hone h
  have hp := (sub_pos.mpr hw).trans_le hc
  let d := 1 - (q 0-1)/c
  have hd : 0 ≤ d := sub_nonneg.mpr ((div_le_one hp).mpr hc)
  have hd' : d ≤ L := (sub_le_self 1 (div_nonneg (sub_nonneg.mpr hw.le) hp.le)).trans hl.le
  have hi : IntervalIntegrable q volume 0 d := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hd]
    exact hm.mono (Icc_subset_Icc le_rfl hd')
  have hi' : IntervalIntegrable q volume d L := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hd']
    exact hm.mono (Icc_subset_Icc hd le_rfl)
  have ha : (∫ t in (0:ℝ)..d, q t) ≤ ∫ _ in (0:ℝ)..d, q 0 :=
    intervalIntegral.integral_mono_on hd hi intervalIntegrable_const
      (fun t ht => hm ⟨le_rfl,hd.trans hd'⟩ ⟨ht.1,ht.2.trans hd'⟩ ht.1)
  have hb : (∫ t in d..L, q t) ≤ ∫ t in d..L, 1+c-c*t :=
    intervalIntegral.integral_mono_on hd' hi'
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      (fun t ht => hline _ ⟨hd.trans ht.1,ht.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ha
  rw [intervalIntegral.integral_sub (f := fun _ => 1+c) (g := fun t => c*t) intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      integral_id] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi']
  refine (add_le_add ha hb).trans ?_
  have hd0 : c*d = 1+c-q 0 := by
    dsimp [d]
    field_simp
    ring
  apply (le_div_iff₀ (by linarith : 0 < 2*(q 0-1))).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  have hpos := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hw'))
    (show 0 ≤ q 0 by linarith)
  have hs := mul_nonneg (sub_nonneg.mpr hw.le) (sq_nonneg (1+c-c*L))
  linarith only [hpos,hs,congrArg (fun z : ℝ => z*(q 0-1)*(c*d-(1+c-q 0))) hd0]

end Hollow.Chord

assert_kernel_only Hollow.Chord.support
assert_kernel_only Hollow.Chord.clipped
#print axioms Hollow.Chord.clipped

namespace Hollow.Chord

variable {K : Set (ℝ × ℝ)} {x L a b : ℝ}

noncomputable def width (K : Set (ℝ × ℝ)) (t : ℝ) :=
  sSup (level K t) - sInf (level K t)

theorem compact_level (hk : IsCompact K) (t : ℝ) : IsCompact (level K t) := by
  let F := fun p : ℝ × ℝ => (p.1,p.2+t)
  have hc : Continuous F := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have he : level K t = Prod.fst '' (K ∩ F ⁻¹' K) := by
    ext x
    constructor
    · rintro ⟨a,ha,hat⟩
      exact ⟨(x,a),⟨ha,hat⟩,rfl⟩
    · rintro ⟨⟨x,a⟩,⟨ha,hat⟩,rfl⟩
      exact ⟨a,ha,hat⟩
  rw [he]
  exact (hk.inter_right (hk.isClosed.preimage hc)).image continuous_fst

private theorem nested (hK : Convex ℝ K) (ha : 0 ≤ a) (hab : a ≤ b) :
    level K b ⊆ level K a := by
  rintro y ⟨u,hu,hub⟩
  have hc : Convex ℝ {t : ℝ | (y,t) ∈ K} := by
    intro p hp q hq r s hr hs he
    have hm := hK (show (y,p) ∈ K from hp) (show (y,q) ∈ K from hq) hr hs he
    change (r*y+s*y,r*p+s*q) ∈ K at hm
    rw [← add_mul,he,one_mul] at hm
    exact hm
  exact ⟨u,hu,hc.ordConnected.out (show u ∈ {t : ℝ | (y,t) ∈ K} from hu)
    hub ⟨le_add_of_nonneg_right ha,add_le_add_right hab _⟩⟩

private theorem span_le (hk : IsCompact K) {u v t : ℝ}
    (hu : u ∈ level K t) (hv : v ∈ level K t) : v-u ≤ width K t :=
  sub_le_sub (le_csSup (compact_level hk t).bddAbove hv)
    (csInf_le (compact_level hk t).bddBelow hu)

/-- The area estimate for the integral of the actual chord-level widths.
It holds for every available L > 1, including the maximum vertical length. -/
theorem planar_profile (hK : Convex ℝ K) (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hh : Disjoint (grid {x : ℝ | ∃ k : ℤ, x = k}) (interior K))
    (hl : 1 < L) (hL : x ∈ level K L) (hw : 1 < width K 0) (hw' : width K 0 ≤ 2) :
    (∫ t in (0:ℝ)..L, width K t) ≤ (width K 0)^2 / (2*(width K 0-1)) := by
  have hne : ∀ t ∈ Icc (0:ℝ) L, (level K t).Nonempty :=
    fun _ ht => ⟨x,nested hK ht.1 ht.2 hL⟩
  have low : ∀ t ∈ Icc (0:ℝ) L, sInf (level K t) ∈ level K t :=
    fun t ht => (compact_level hk t).sInf_mem (hne t ht)
  have high : ∀ t ∈ Icc (0:ℝ) L, sSup (level K t) ∈ level K t :=
    fun t ht => (compact_level hk t).sSup_mem (hne t ht)
  have h1 : 1 ∈ Icc (0:ℝ) L := ⟨zero_le_one,hl.le⟩
  have hone : width K 1 ≤ 1 := by
    have hd := hollow_level hK hi hL hl hh
    let u := sInf (level K 1)
    let v := sSup (level K 1)
    change v-u ≤ 1
    by_contra! h
    have ho : Ioo u v ⊆ interior (level K 1) :=
      interior_maximal ((Ioo_subset_Icc_self).trans
        ((level_convex hK).ordConnected.out (low 1 h1) (high 1 h1))) isOpen_Ioo
    apply Set.disjoint_left.mp hd (show (⌊u⌋:ℝ)+1 ∈ {x : ℝ | ∃ k : ℤ, x = k} from
      ⟨⌊u⌋+1, by simp⟩)
    exact ho ⟨Int.lt_floor_add_one _,by linarith [Int.floor_le u]⟩
  apply clipped hl hw hw' hone
  · intro a ha b hb hab
    exact span_le hk (nested hK ha.1 hab (low b hb)) (nested hK ha.1 hab (high b hb))
  · intro a ha b hb
    have ha' : a ∈ Icc (0:ℝ) L := ⟨ha.1,(ha.2.trans hl).le⟩
    have hb' : b ∈ Icc (0:ℝ) L := ⟨zero_le_one.trans hb.1.le,hb.2⟩
    have hp := sub_pos.mpr (ha.2.trans hb.1)
    let r := (b-1)/(b-a)
    let s := (1-a)/(b-a)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hb.1.le) hp.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr ha.2.le) hp.le
    have he : r+s = 1 := by
      dsimp [r,s]
      rw [← add_div,show b-1+(1-a) = b-a by ring,div_self hp.ne']
    have ht : r*a+s*b = 1 := by
      dsimp [r,s]
      field_simp
      ring
    have hlow := level_mix hK (low a ha') (low b hb') hr hs he
    have hhigh := level_mix hK (high a ha') (high b hb') hr hs he
    rw [ht] at hlow hhigh
    have hc := (span_le hk hlow hhigh).trans hone
    simp only [smul_eq_mul] at hc
    have hle : r*width K a + s*width K b ≤ 1 := by
      unfold width
      linarith only [hc]
    dsimp [r,s] at hle
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_one hp] at hle
    exact hle

end Hollow.Chord

assert_kernel_only Hollow.Chord.compact_level
#print axioms Hollow.Chord.compact_level
assert_kernel_only Hollow.Chord.planar_profile
#print axioms Hollow.Chord.planar_profile

namespace Hollow.Chord

/-- The same bound for the integral of the one-dimensional Lebesgue measures. -/
theorem planar_measure_profile {K : Set (ℝ × ℝ)} {x L : ℝ}
    (hK : Convex ℝ K) (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hh : Disjoint (grid {x : ℝ | ∃ k : ℤ, x = k}) (interior K))
    (hl : 1 < L) (hL : x ∈ level K L) (hw : 1 < width K 0) (hw' : width K 0 ≤ 2) :
    (∫ t in (0:ℝ)..L, volume.real (level K t)) ≤ (width K 0)^2 / (2*(width K 0-1)) := by
  refine le_trans (le_of_eq ?_) (planar_profile hK hk hi hh hl hL hw hw')
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (zero_le_one.trans hl.le)] at ht
  have hn : (level K t).Nonempty := ⟨x,nested hK ht.1 ht.2 hL⟩
  have hc := compact_level hk t
  have he : level K t = Icc (sInf (level K t)) (sSup (level K t)) :=
    Subset.antisymm (fun _ h => ⟨csInf_le hc.bddBelow h,le_csSup hc.bddAbove h⟩)
      ((level_convex hK).ordConnected.out (hc.sInf_mem hn) (hc.sSup_mem hn))
  change volume.real (level K t) = width K t
  rw [he,Real.volume_real_Icc_of_le (csInf_le hc.bddBelow (hc.sSup_mem hn))]
  rfl

end Hollow.Chord

assert_kernel_only Hollow.Chord.planar_measure_profile
#print axioms Hollow.Chord.planar_measure_profile
