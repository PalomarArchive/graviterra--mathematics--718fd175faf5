module

public import TetraStereo.HollowFacet

@[expose] public section

/-! Integer moment comparison from the Brunn–Minkowski inequalities
from the full body to its caps. Heights are normalized by the comparison
mean. No inscribed pyramid or base facet is assumed. -/
open MeasureTheory Set Filter
namespace Hollow.Facet
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {h : E → ℝ} {H W : ℝ} {n : ℕ}

theorem unit_mass (n : ℕ) (W : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, W * (1-t)^n) = W / ((n:ℝ)+1) := by
  have b := beta n 0
  rw [Nat.factorial_succ (n+0)] at b
  simp only [weight, Nat.cast_zero,zero_add,pow_zero,one_mul,Nat.add_zero,
    Nat.factorial_one,Nat.cast_one,mul_one,Nat.cast_mul,Nat.cast_add] at b
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,b]
  field_simp

theorem mean_peak (hw : 0 < W) (hp : 0 < H) (hm : Measurable h)
    (bb : ∀ᵐ x ∂μ, h x ∈ Icc 0 H) (bm : CapChord n W H μ h)
    (av : (∫ x, h x ∂μ) ≤ W / ((n:ℝ)+1)) : H ≤ 1 := by
  obtain ⟨hi,eq⟩ := layers hm bb 0
  simp only [weight, Nat.cast_zero,zero_add,pow_zero,one_mul,pow_one] at hi eq
  let f := fun t : ℝ => W * (1-t)^n
  have cf : Continuous (fun t => f (t/H)) := by unfold f; fun_prop
  have le : (∫ t in Ioc (0:ℝ) H, f (t/H)) ≤ (∫ x, h x ∂μ) := by
    rw [eq]
    apply integral_mono_ae (cf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨g,hg,_,hyp⟩ := bm H ⟨hp,le_rfl⟩
    have hs : t/H ∈ Ioc (0:ℝ) 1 := ⟨div_pos ht.1 hp,(div_le_one hp).mpr ht.2⟩
    have hgt := hyp _ hs
    rw [div_mul_cancel₀ t hp.ne'] at hgt
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hs.2)
        (le_add_of_nonneg_right (mul_nonneg hs.1.le hg)) n) hw.le) hgt
  rw [← intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_comp_div f hp.ne',
    zero_div,div_self hp.ne',intervalIntegral.integral_of_le zero_le_one] at le
  unfold f at le
  rw [unit_mass,smul_eq_mul] at le
  exact (mul_le_mul_iff_left₀ (show 0 < W / ((n:ℝ)+1) by positivity)).mp
    (by rw [one_mul]; exact le.trans av)

omit [IsFiniteMeasure μ] in
theorem crossing (hw : 0 < W) (bb : ∀ᵐ x ∂μ, h x ∈ Icc 0 H)
    (bm : CapChord n W H μ h) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      (t < c → W * (1-t)^n ≤ cap μ h t) ∧ (c < t → cap μ h t ≤ W * (1-t)^n) := by
  let D := insert (0:ℝ) {t ∈ Ioc (0:ℝ) 1 | W * (1-t)^n < cap μ h t}
  have ub : BddAbove D := by
    refine ⟨1,?_⟩
    rintro t (rfl|ht)
    · exact zero_le_one
    · exact ht.1.2
  have z : (0:ℝ) ∈ D := mem_insert _ _
  refine ⟨sSup D,le_csSup ub z,fun t ht => ⟨?_,?_⟩⟩
  · intro lt
    obtain ⟨y,hy,gt⟩ := exists_lt_of_lt_csSup ⟨0,z⟩ lt
    rcases hy with rfl | ⟨hy,hy'⟩
    · exact absurd gt (not_lt_of_ge ht.1.le)
    have bound : y ≤ H := by
      by_contra! bad
      have nul : μ {x | y ≤ h x} = 0 := by
        apply measure_mono_null (t := {x | ¬ h x ∈ Icc 0 H}) _ (ae_iff.mp bb)
        exact fun x hx hc => bad.not_ge (le_trans hx hc.2)
      have eq : cap μ h y = 0 := by simp [cap,Measure.real,nul]
      have nn := mul_nonneg hw.le (pow_nonneg (sub_nonneg.mpr hy.2) n)
      exact (nn.trans_lt hy').ne eq.symm
    obtain ⟨g,hg,eq,line⟩ := bm y ⟨hy.1,bound⟩
    have large : 1-y ≤ g := by
      by_contra! bad
      rw [eq] at hy'
      exact hy'.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg bad.le n) hw.le)
    have sp : 0 < t/y := div_pos ht.1 hy.1
    have a := line _ ⟨sp,(div_le_one hy.1).mpr gt.le⟩
    have id := div_mul_cancel₀ t hy.1.ne'
    rw [id] at a
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sub_nonneg.mpr ht.2) ?_ n) hw.le) a
    linarith [mul_le_mul_of_nonneg_left large sp.le]
  · intro gt
    by_contra! bad
    exact gt.not_ge (le_csSup ub (show t ∈ D from Or.inr ⟨ht,bad⟩))

/-- Integral form of Berwald's mean-to-moment comparison with an explicit
cap chord input. Normalize h by (n+1) times its average. -/
theorem berwald (hw : 0 < W) (hp : 0 < H) (hm : Measurable h)
    (bb : ∀ᵐ x ∂μ, h x ∈ Icc 0 H) (bm : CapChord n W H μ h)
    (av : (∫ x, h x ∂μ) ≤ W / ((n:ℝ)+1)) (r : ℕ) :
    (∫ x, h x^(r+1) ∂μ) ≤
      (n.factorial:ℝ) * (r+1).factorial / (n+r+1).factorial * W := by
  obtain ⟨c,hc,sign⟩ := crossing hw bb bm
  have mx := mean_peak hw hp hm bb bm av
  have b1 : ∀ᵐ x ∂μ, h x ∈ Icc 0 1 :=
    bb.mono (fun _ hx => ⟨hx.1,hx.2.trans mx⟩)
  obtain ⟨hwc,eq⟩ := layers hm b1 r
  obtain ⟨hc0,avg⟩ := layers hm b1 0
  simp only [weight, Nat.cast_zero,zero_add,pow_zero,one_mul,pow_one] at hc0 avg
  let g := fun t : ℝ => W * (1-t)^n
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have cG : Continuous g := by unfold g; fun_prop
  have gi : Integrable g ν := cG.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have wgi : Integrable (fun t => weight r t * g t) ν :=
    ((weight_cont _).mul cG).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have le : (∫ t, weight r t * cap μ h t + weight r c * g t ∂ν) ≤
      ∫ t, weight r t * g t + weight r c * cap μ h t ∂ν := by
    apply integral_mono_ae (hwc.add (gi.const_mul _)) (wgi.add (hc0.const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Pi.add_apply]
    have mono (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) : weight r x ≤ weight r y :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy r) (by positivity)
    rcases lt_trichotomy t c with lt|eq|gt
    · have h1 : g t ≤ cap μ h t := (sign t ht).1 lt
      linarith only [mul_nonneg (sub_nonneg.mpr (mono t c ht.1.le lt.le)) (sub_nonneg.mpr h1)]
    · rw [eq,add_comm]
    · have h1 : cap μ h t ≤ g t := (sign t ht).2 gt
      linarith only [mul_nonneg (sub_nonneg.mpr (mono c t hc gt.le)) (sub_nonneg.mpr h1)]
  rw [integral_add hwc (gi.const_mul _),integral_add wgi (hc0.const_mul _),
    integral_const_mul (weight r c),integral_const_mul (weight r c)] at le
  have pos : 0 ≤ weight r c := by unfold weight; positivity
  have mean : (∫ t, cap μ h t ∂ν) ≤ ∫ t, g t ∂ν := by
    unfold ν g
    rw [← avg,unit_mass]
    exact av
  have hle := le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left mean pos))
  have eG : (∫ t, weight r t * g t ∂ν) =
      (n.factorial:ℝ) * (r+1).factorial / (n+r+1).factorial * W := by
    unfold ν g
    simp_rw [mul_comm W,← mul_assoc]
    rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_mul_const,beta]
  rw [eq,← eG]
  exact le_of_add_le_add_right hle

omit [IsFiniteMeasure μ] in
theorem CapChord.divide {b : ℝ} (bm : CapChord n W H μ h) (bp : 0 < b) :
    CapChord n W (H/b) μ (fun x => h x / b) := by
  have eq (t : ℝ) : cap μ (fun x => h x / b) t = cap μ h (t*b) := by
    simp only [cap,le_div_iff₀ bp]
  intro t ht
  obtain ⟨g,hg,c,bd⟩ := bm (t*b) ⟨mul_pos ht.1 bp,(le_div_iff₀ bp).mp ht.2⟩
  refine ⟨g,hg,(eq t).trans c,fun s hs => ?_⟩
  rw [eq,mul_assoc]
  exact bd s hs

/-- In the normalization M = n! times base mass, I = (n+1)! times
the first integral, the r-th normalized moment is at most I^r / M^(r-1). -/
theorem factorial_comparison (hw : 0 < W) (hp : 0 < H) (hm : Measurable h)
    (bb : ∀ᵐ x ∂μ, h x ∈ Icc 0 H) (bm : CapChord n W H μ h)
    {M I : ℝ} (mass : M = (n.factorial : ℝ) * W)
    (first : I = ((n+1).factorial : ℝ) * ∫ x, h x ∂μ) (hi : 0 < I) (r : ℕ) :
    M^r * (((n+r+1).factorial : ℝ) / (r+1).factorial * ∫ x, h x^(r+1) ∂μ)
      ≤ I^(r+1) := by
  have mp : 0 < M := by rw [mass]; positivity
  have bp := div_pos hi mp
  have av : (∫ x, h x / (I/M) ∂μ) ≤ W / ((n:ℝ)+1) := by
    rw [integral_div]
    apply le_of_eq
    have aux : I = ((n:ℝ)+1) * (n.factorial:ℝ) * ∫ x, h x ∂μ := by
      rw [first, Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    rw [mass,aux]
    ring
  have cmp := berwald hw (div_pos hp bp) (hm.div_const _) (bb.mono fun _ hx =>
    ⟨div_nonneg hx.1 bp.le,div_le_div_of_nonneg_right hx.2 bp.le⟩) (bm.divide bp) av r
  simp_rw [div_pow] at cmp
  rw [integral_div,pow_succ M] at cmp
  field_simp at cmp ⊢
  rw [mass] at cmp ⊢
  exact (le_of_mul_le_mul_right (by convert cmp using 1 <;> ring)
    (show 0 < (n.factorial:ℝ) * W by positivity))

end Hollow.Facet
assert_kernel_only Hollow.Facet.CapChord.divide
assert_kernel_only Hollow.Facet.factorial_comparison
#print axioms Hollow.Facet.factorial_comparison
assert_kernel_only Hollow.Facet.layers
assert_kernel_only Hollow.Facet.unit_mass
assert_kernel_only Hollow.Facet.mean_peak
assert_kernel_only Hollow.Facet.crossing
assert_kernel_only Hollow.Facet.berwald
#print axioms Hollow.Facet.berwald
