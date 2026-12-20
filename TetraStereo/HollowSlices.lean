module

public import TetraStereo.HollowFacet
public import TetraStereo.HollowSimplex
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-! Slicing a compact set. The mass of a slice is upper semicontinuous
even when it jumps at the boundary. We normalize the level parameter
by any positive number, which can exceed or fall below the maximum. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Hollow.Slicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {K : Set (ℝ × E)} {x : ℝ}

def fibre (K : Set (ℝ × E)) (x : ℝ) : Set E := (fun y => (x,y)) ⁻¹' K
def mass (K : Set (ℝ × E)) (x : ℝ) : ℝ := volume.real (fibre K x)
def base (K : Set (ℝ × E)) := Prod.fst '' K
def band (K : Set (ℝ × E)) (t : ℝ) := {x ∈ base K | t ≤ mass K x}

omit [MeasureSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem compact (hk : IsCompact K) (x : ℝ) : IsCompact (fibre K x) := by
  have sub : fibre K x ⊆ Prod.snd '' K := fun y hy => ⟨(x,y),hy,rfl⟩
  exact (hk.image continuous_snd).of_isClosed_subset
    (hk.isClosed.preimage (continuous_const.prodMk continuous_id')) sub

theorem upper (hk : IsCompact K) : UpperSemicontinuous (mass K) := by
  intro x b hb
  have ht : volume (fibre K x) < ENNReal.ofReal b :=
    (ENNReal.lt_ofReal_iff_toReal_lt (compact hk x).measure_lt_top.ne).mpr hb
  obtain ⟨U,sub,op,small⟩ := (fibre K x).exists_isOpen_lt_of_lt _ ht
  let F := Prod.fst '' (K ∩ Prod.snd ⁻¹' Uᶜ)
  have hc : IsClosed F := ((hk.inter_right (op.isClosed_compl.preimage
    continuous_snd)).image continuous_fst).isClosed
  have out : x ∈ Fᶜ := by
    rintro ⟨⟨y,z⟩,⟨p,q⟩,rfl⟩
    exact q (sub p)
  filter_upwards [hc.isOpen_compl.mem_nhds out] with y hy
  have under : fibre K y ⊆ U := by
    intro z hz
    by_contra bad
    exact hy ⟨(y,z),⟨hz,bad⟩,rfl⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt (compact hk y).measure_lt_top.ne).mp
    (lt_of_le_of_lt (measure_mono under) small)

theorem compact_band (hk : IsCompact K) (t : ℝ) : IsCompact (band K t) :=
  (hk.image continuous_fst).inter_right ((upper hk).isClosed_preimage t)

theorem maximum (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ x ∈ base K, ∀ y ∈ base K, mass K y ≤ mass K x := by
  exact ((upper hk).upperSemicontinuousOn (base K)).exists_isMaxOn
    (hn.image Prod.fst) (hk.image continuous_fst)

theorem measurable (hk : IsCompact K) : Measurable (mass K) :=
  (measurable_measure_prodMk_left hk.measurableSet).ennreal_toReal

theorem fubini (hk : IsCompact K) :
    volume.real K = ∫ x in base K, mass K x := by
  have hf : ∀ x, volume (fibre K x) < ⊤ := fun x => (compact hk x).measure_lt_top
  have hm : Measurable (fun x => volume (fibre K x)) :=
    measurable_measure_prodMk_left hk.measurableSet
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_apply hk.measurableSet]
  change (∫⁻ x, volume (fibre K x)).toReal = _
  rw [← integral_toReal hm.aemeasurable (Eventually.of_forall hf)]
  change (∫ x, mass K x) = _
  apply Eq.symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have e : fibre K x = ∅ := eq_empty_of_forall_notMem fun y hy => hx ⟨(x,y),hy,rfl⟩
  simp [mass,e]

theorem bounded_mass (hk : IsCompact K) : IntegrableOn (mass K) (base K) := by
  have fin : volume (base K) < ⊤ := (hk.image continuous_fst).measure_lt_top
  let : IsFiniteMeasure (volume.restrict (base K)) := ⟨by simpa using fin⟩
  let B := Prod.snd '' K
  refine (integrable_const (μ := volume.restrict (base K)) (volume.real B)).mono'
    (measurable hk).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mass K x from measureReal_nonneg)]
  exact measureReal_mono (fun y hy => ⟨(x,y),hy,rfl⟩ : fibre K x ⊆ B)
    (hk.image continuous_snd).measure_lt_top.ne

theorem bands (hk : IsCompact K) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => volume.real (band K (a*t))) (Ioc (0:ℝ) 1) ∧
    (∫ t in Ioc (0:ℝ) 1, volume.real (band K (a*t))) =
      ∫ x in base K, min (mass K x / a) 1 := by
  let ν := volume.restrict (base K)
  have fin : volume (base K) < ⊤ := (hk.image continuous_fst).measure_lt_top
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using fin⟩
  let h := fun x => min (mass K x / a) 1
  have hm : Measurable h := ((measurable hk).div_const _).min measurable_const
  have bb : ∀ᵐ x ∂ν, h x ∈ Icc 0 1 := Eventually.of_forall fun x =>
    ⟨le_min (div_nonneg measureReal_nonneg ha.le) zero_le_one,min_le_right _ _⟩
  obtain ⟨hi,eq⟩ := Facet.layers hm bb 0
  simp only [Facet.weight, Nat.cast_zero,zero_add,pow_zero,one_mul,pow_one] at hi eq
  have same : (fun t => volume.real (band K (a*t))) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      Facet.cap ν h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change volume.real (band K (a*t)) = (volume.restrict (base K)).real {x | t ≤ h x}
    rw [measureReal_restrict_apply (measurableSet_le measurable_const hm)]
    congr 1
    ext x
    simp [band,h,ht.2,le_div_iff₀ ha,mul_comm a,and_comm]
  exact ⟨hi.congr same.symm,(integral_congr_ae same).trans eq.symm⟩

theorem band_le (hk : IsCompact K) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioc (0:ℝ) 1, volume.real (band K (a*t))) ≤ volume.real K / a := by
  rw [(bands hk ha).2, fubini hk,← integral_div]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun _ => le_min (div_nonneg measureReal_nonneg ha.le) zero_le_one)
    ((bounded_mass hk).div_const _) (Eventually.of_forall fun _ => min_le_left _ _)

theorem band_eq (hk : IsCompact K) {a : ℝ} (ha : 0 < a)
    (bd : ∀ x ∈ base K, mass K x ≤ a) :
    (∫ t in Ioc (0:ℝ) 1, volume.real (band K (a*t))) = volume.real K / a := by
  rw [(bands hk ha).2,fubini hk,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (hk.image continuous_fst).measurableSet] with x hx
  exact min_eq_left ((div_le_one ha).mpr (bd x hx))

theorem max_pos (hk : IsCompact K) (hv : 0 < volume.real K)
    (hx : ∀ y ∈ base K, mass K y ≤ mass K x) : 0 < mass K x := by
  by_contra! bad
  rw [fubini hk] at hv
  exact hv.not_ge (integral_nonpos_of_ae
    ((ae_restrict_mem (hk.image continuous_fst).measurableSet).mono fun y hy =>
        (hx y hy).trans bad))

end Hollow.Slicing
assert_kernel_only Hollow.Slicing.upper
assert_kernel_only Hollow.Slicing.maximum
assert_kernel_only Hollow.Slicing.fubini
assert_kernel_only Hollow.Slicing.bands
assert_kernel_only Hollow.Slicing.band_le
assert_kernel_only Hollow.Slicing.band_eq
#print axioms Hollow.Slicing.band_eq
