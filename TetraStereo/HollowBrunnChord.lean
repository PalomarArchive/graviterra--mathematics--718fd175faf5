module

public import TetraStereo.HollowBrunn
public import TetraStereo.HollowFubiniCone

@[expose] public section

/-! Supporting line through the unit chord level.
The proof supplies the general chord integral estimate of Liu–Tang–Tao–Zhang
for a compact convex body in split coordinates, without postulating concavity. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Chord
open Simplex
variable {n : ℕ} {K : Set (Vec n × ℝ)} {x : Vec n} {L a b : ℝ}

theorem compact_all (hk : IsCompact K) (t : ℝ) : IsCompact (level K t) := by
  let F := fun p : Vec n × ℝ => (p.1,p.2+t)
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

theorem nested_all (hK : Convex ℝ K) (ha : 0 ≤ a) (hab : a ≤ b) :
    level K b ⊆ level K a := by
  rintro y ⟨u,hu,hub⟩
  have hc : Convex ℝ {t : ℝ | (y,t) ∈ K} := by
    intro p hp q hq r s hr hs he
    have hm := hK (show (y,p) ∈ K from hp) (show (y,q) ∈ K from hq) hr hs he
    change (r • y+s • y,r*p+s*q) ∈ K at hm
    rw [← add_smul,he,one_smul] at hm
    exact hm
  exact ⟨u,hu,hc.ordConnected.out (show u ∈ {t : ℝ | (y,t) ∈ K} from hu)
    hub ⟨le_add_of_nonneg_right ha,add_le_add_right hab _⟩⟩


theorem supporting_line (hn : 0 < n) (hK : Convex ℝ K) (hk : IsCompact K)
    (hl : 1 < L) (hL : x ∈ level K L) (hp : 0 < volume.real (Prod.fst '' K)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(L-1) ∧ ∀ t ∈ Icc (0:ℝ) L,
      0 ≤ 1+c-c*t ∧ volume.real (level K t) ≤ volume.real (level K 1) * (1+c-c*t)^n := by
  have lp := zero_lt_one.trans hl
  have en : 0 < volume.real (level K 1) :=
    lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.mpr ((div_lt_one lp).mpr hl)) _) hp)
      (cone_profile hK hk lp hL ⟨zero_le_one,hl.le⟩)
  let f := fun t => (volume.real (level K t)) ^ (n:ℝ)⁻¹
  have fp : 0 < f 1 := Real.rpow_pos_of_pos en _
  have fn (t) : 0 ≤ f t := Real.rpow_nonneg measureReal_nonneg _
  have fv (t) : (f t)^n = volume.real (level K t) :=
    Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'
  let q := fun t => f t / f 1
  have q1 : q 1 = 1 := div_self fp.ne'
  have q0 : 1 ≤ q 0 := by
    apply (one_le_div fp).mpr
    apply le_of_pow_le_pow_left₀ hn.ne' (fn 0)
    rw [fv,fv]
    exact measureReal_mono (nested_all hK le_rfl zero_le_one) (compact_all hk 0).measure_lt_top.ne
  have chord : ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ioc (1:ℝ) L,
      (b-1)*q a + (1-a)*q b ≤ b-a := by
    intro a ha b hb
    have pa := sub_pos.mpr (ha.2.trans hb.1)
    let r := (b-1)/(b-a)
    let s := (1-a)/(b-a)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hb.1.le) pa.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr ha.2.le) pa.le
    have he : r+s = 1 := by
      dsimp [r,s]
      rw [← add_div,show b-1+(1-a) = b-a by ring,div_self pa.ne']
    have he' : r*a+s*b = 1 := by unfold r s; field_simp; ring
    have aa := nested_all hK ha.1 (ha.2.trans hl).le hL
    have bb := nested_all hK (zero_le_one.trans hb.1.le) hb.2 hL
    have mix : ∀ u ∈ level K a, ∀ v ∈ level K b, r • u + s • v ∈ level K 1 := by
      intro u hu v hv
      simpa only [he'] using level_mix hK hu hv hr hs he
    have bound := Slicing.weighted (compact_all hk a) (compact_all hk b) (compact_all hk 1)
      ⟨x,aa⟩ ⟨x,bb⟩ hr hs mix (fn a) (fn b) (fv a).le (fv b).le
    have le := le_of_pow_le_pow_left₀ hn.ne' (fn 1) (bound.trans (fv 1).ge)
    unfold r s at le
    unfold q
    field_simp at le ⊢
    linarith only [le]
  obtain ⟨c,hc,bd⟩ := support hl q1.le chord
  have aux (t) (ht : t ∈ Icc (0:ℝ) L) : 0 ≤ 1+c-c*t :=
    (div_nonneg (fn t) fp.le).trans (bd t ht)
  refine ⟨c,(sub_nonneg.mpr q0).trans hc,(le_div_iff₀ (sub_pos.mpr hl)).mpr ?_,fun t ht => ?_⟩
  · linarith only [aux L ⟨lp.le,le_rfl⟩]
  refine ⟨aux t ht,?_⟩
  rw [← fv,← fv,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (fn t) ((div_le_iff₀ fp).mp (bd t ht)) _

theorem finite_integral (hn : 0 < n) (hK : Convex ℝ K) (hk : IsCompact K)
    (hl : 1 < L) (hL : x ∈ level K L) (hmax : ∀ t : ℝ, (level K t).Nonempty → t ≤ L)
    (hp : 0 < volume.real (Prod.fst '' K)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(L-1) ∧
      volume.real (Prod.fst '' K) ≤ volume.real (level K 1) * (1+c)^n ∧
      volume.real K ≤ volume.real (level K 1) * ∫ t in (0:ℝ)..L, (1+c-c*t)^n := by
  obtain ⟨c,hc,cl,bd⟩ := supporting_line hn hK hk hl hL hp
  have lp := (zero_lt_one.trans hl).le
  refine ⟨c,hc,cl,?_,?_⟩
  · simpa only [level_zero,mul_zero,sub_zero] using (bd 0 ⟨le_rfl,lp⟩).2
  have hm : AntitoneOn (fun t => volume.real (level K t)) (Icc 0 L) :=
    fun u hu _ _ le => measureReal_mono (nested_all hK hu.1 le) (compact_all hk u).measure_lt_top.ne
  rw [volume_profile hK hk lp hmax,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on lp ?_ ?_ (fun t ht => (bd t ht).2)
  · apply AntitoneOn.intervalIntegrable
    rwa [uIcc_of_le lp]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

end Hollow.Chord
assert_kernel_only Hollow.Chord.compact_all
assert_kernel_only Hollow.Chord.nested_all
assert_kernel_only Hollow.Chord.supporting_line
assert_kernel_only Hollow.Chord.finite_integral
#print axioms Hollow.Chord.finite_integral
