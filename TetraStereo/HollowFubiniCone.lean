module

public import TetraStereo.HollowFubini
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Sharp cone and cylinder bounds for the volume of a convex body -/

open Set MeasureTheory Module

namespace Hollow.Chord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {K : Set (E × ℝ)} {x : E} {L t : ℝ}

private theorem subset_base {E : Type*} (K : Set (E × ℝ)) (t : ℝ) :
    level K t ⊆ Prod.fst '' K := by
  rintro x ⟨a,ha,_⟩
  exact ⟨(x,a),ha,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem cylinder_bound (hK : Convex ℝ K) (hk : IsCompact K) (hl : 0 ≤ L)
    (hmax : ∀ t : ℝ, (level K t).Nonempty → t ≤ L) :
    volume.real K ≤ volume.real (Prod.fst '' K) * L := by
  have hs : compressed K ⊆ (Prod.fst '' K) ×ˢ Icc (0:ℝ) L := by
    rintro ⟨x,t⟩ ⟨ht,hxt⟩
    exact ⟨subset_base K t hxt,ht,hmax t ⟨x,hxt⟩⟩
  have he : volume.real K = volume.real (compressed K) :=
    congrArg ENNReal.toReal (volume_compressed hK hk)
  rw [he]
  refine (measureReal_mono hs
    ((hk.image continuous_fst).prod isCompact_Icc).measure_lt_top.ne).trans ?_
  change (volume.prod volume).real _ ≤ _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le hl,sub_zero]

theorem cone_profile (hK : Convex ℝ K) (hk : IsCompact K) (hl : 0 < L)
    (hx : x ∈ level K L) (ht : t ∈ Icc 0 L) :
    (1-t/L) ^ finrank ℝ E * volume.real (Prod.fst '' K) ≤ volume.real (level K t) := by
  have hp : 0 ≤ 1-t/L := sub_nonneg.mpr ((div_le_one hl).mpr ht.2)
  have hs : AffineMap.homothety x (1-t/L) '' (Prod.fst '' K) ⊆ level K t := by
    rintro _ ⟨y,hy,rfl⟩
    have he : AffineMap.homothety x (1-t/L) y = (1-t/L) • y + (t/L) • x := by
      rw [AffineMap.homothety_apply]
      change (1-t/L) • (y-x) + x = _
      rw [smul_sub,sub_smul,one_smul,sub_smul,one_smul]
      abel
    rw [he]
    exact homothety hK hy hx hl ht.1 ht.2
  have hfin : volume (level K t) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_base K t)) (hk.image continuous_fst).measure_lt_top
  have hm := measureReal_mono hs hfin.ne
  rw [measureReal_def,Measure.addHaar_image_homothety,abs_of_nonneg (pow_nonneg hp _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hp _)] at hm
  exact hm

theorem cone_bound (hK : Convex ℝ K) (hk : IsCompact K) (hl : 0 < L)
    (hx : x ∈ level K L) (hmax : ∀ t : ℝ, (level K t).Nonempty → t ≤ L) :
    volume.real (Prod.fst '' K) * L / ((finrank ℝ E : ℝ)+1) ≤ volume.real K := by
  have hm : AntitoneOn (fun t => volume.real (level K t)) (Icc 0 L) := by
    intro a ha b hb hab
    have hfin : volume (level K a) < ⊤ :=
      lt_of_le_of_lt (measure_mono (subset_base K a)) (hk.image continuous_fst).measure_lt_top
    refine measureReal_mono ?_ hfin.ne
    intro y hy
    rcases ha.1.eq_or_lt with h|h
    · rw [← h,level_zero]
      exact subset_base K b hy
    · simpa only [← add_smul,sub_add_cancel,one_smul] using
        homothety hK (subset_base K b hy) hy (h.trans_le hab) ha.1 hab
  have hi : IntervalIntegrable (fun t => volume.real (level K t)) volume 0 L := by
    apply AntitoneOn.intervalIntegrable
    rwa [uIcc_of_le hl.le]
  let n := finrank ℝ E
  have hc : Continuous (fun t => (1-t/L) ^ n * volume.real (Prod.fst '' K)) :=
    ((continuous_const.sub (continuous_id.div_const _)).pow _).mul continuous_const
  rw [volume_profile hK hk hl.le hmax]
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on hl.le
    (hc.intervalIntegrable _ _) hi (fun _ ht => cone_profile hK hk hl hx ht))
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_div (fun s => (1-s)^n) hl.ne',
    zero_div,div_self hl.ne',intervalIntegral.integral_comp_sub_left (fun s => s^n),
    sub_self,sub_zero,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,smul_eq_mul]
  dsimp [n]
  ring

end Hollow.Chord

assert_kernel_only Hollow.Chord.cylinder_bound
#print axioms Hollow.Chord.cylinder_bound
assert_kernel_only Hollow.Chord.cone_profile
#print axioms Hollow.Chord.cone_profile
assert_kernel_only Hollow.Chord.cone_bound
#print axioms Hollow.Chord.cone_bound
