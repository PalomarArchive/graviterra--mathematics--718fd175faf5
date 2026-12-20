module

public import TetraStereo.HollowRoof
public import TetraStereo.HollowBrunnCaps

@[expose] public section

/-! Existence of the affine volume majorant at a marked interior base point. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Hollow.Marked
open Diameter
variable {k j : ℕ} {K : Set (Space k × Space j)}

def fibre (K : Set (Space k × Space j)) (x : Space k) : Set (Space j) := (fun y => (x,y)) ⁻¹' K
def mass (K : Set (Space k × Space j)) (x : Space k) : ℝ := volume.real (fibre K x)
def base (K : Set (Space k × Space j)) := Prod.fst '' K

theorem compact (hk : IsCompact K) (x : Space k) : IsCompact (fibre K x) := by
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


def solid (K : Set (Space k × Space j)) : Set (Space k × ℝ) :=
  {p | p.1 ∈ base K ∧ 0 ≤ p.2 ∧ p.2^j ≤ mass K p.1}

theorem solid_base (K : Set (Space k × Space j)) (hj : 0 < j) :
    Prod.fst '' solid K = base K := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.1
  intro x hx
  refine ⟨(x,0),⟨hx,le_rfl,?_⟩,rfl⟩
  change (0:ℝ)^j ≤ mass K x
  rw [zero_pow hj.ne']
  exact measureReal_nonneg

theorem solid_convex (cv : Convex ℝ K) (hk : IsCompact K) : Convex ℝ (solid K) := by
  rintro ⟨x,u⟩ ⟨⟨⟨y,z⟩,hz,eq⟩,hu,ub⟩ ⟨a,v⟩ ⟨⟨⟨b,w⟩,hw,eq'⟩,hv,vb⟩ s t hs ht h
  change y = x at eq
  change b = a at eq'
  subst y b
  refine ⟨⟨_,cv hz hw hs ht h,rfl⟩,add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv),?_⟩
  exact Slicing.weighted (compact hk x) (compact hk a) (compact hk (s • x+t • a))
    ⟨z,hz⟩ ⟨w,hw⟩ hs ht (fun _ m _ n => cv m n hs ht h) hu hv ub vb

def root (K : Set (Space k × Space j)) (x : Space k) := (mass K x)^((j:ℝ)⁻¹)

theorem root_solid (hj : 0 < j) {x} (hx : x ∈ base K) : (x,root K x) ∈ solid K :=
  ⟨hx,Real.rpow_nonneg measureReal_nonneg _,
    (Real.rpow_inv_natCast_pow measureReal_nonneg hj.ne').le⟩

theorem solid_compact (hk : IsCompact K) (hj : 0 < j) : IsCompact (solid K) := by
  let M := volume.real (Prod.snd '' K)
  let a := M^((j:ℝ)⁻¹)
  have bd : solid K ⊆ base K ×ˢ Icc 0 a := by
    intro p hp
    refine ⟨hp.1,hp.2.1,?_⟩
    apply le_of_pow_le_pow_left₀ hj.ne' (show 0 ≤ a from Real.rpow_nonneg measureReal_nonneg _)
    rw [show a^j = M from Real.rpow_inv_natCast_pow measureReal_nonneg hj.ne']
    exact hp.2.2.trans (measureReal_mono
      (fun y hy => ⟨(p.1,y),hy,rfl⟩ : fibre K p.1 ⊆ Prod.snd '' K)
      (hk.image continuous_snd).measure_lt_top.ne)
  refine ((hk.image continuous_fst).prod isCompact_Icc).of_isClosed_subset ?_ bd
  have closed := (upperSemicontinuousOn_iff_isClosed_hypograph
    (hk.image continuous_fst).isClosed).mp ((upper hk).upperSemicontinuousOn (base K))
  have eq : solid K = (Prod.snd ⁻¹' Ici (0:ℝ)) ∩
      (fun p : Space k × ℝ => (p.1,p.2^j)) ⁻¹' {p | p.1 ∈ base K ∧ p.2 ≤ mass K p.1} := by
    ext p
    exact ⟨fun ⟨x,y,z⟩ => ⟨y,x,z⟩,fun ⟨y,x,z⟩ => ⟨x,y,z⟩⟩
  rw [eq]
  exact (isClosed_Ici.preimage continuous_snd).inter (closed.preimage (by fun_prop))

/-- A supporting affine function at an interior point. -/
theorem support (cv : Convex ℝ K) (hk : IsCompact K) (hj : 0 < j) {a : Space k}
    (ha : a ∈ interior (base K)) :
    ∃ g : Space k →ᵃ[ℝ] ℝ, g a = root K a ∧ ∀ x ∈ base K, root K x ≤ g x := by
  have hi := ha
  rw [← solid_base K hj] at hi
  obtain ⟨g,top,bd⟩ := Roof.ceiling (solid_compact hk hj) (solid_convex cv hk) hi
  have major (x) (hx : x ∈ base K) : root K x ≤ g x := bd _ (root_solid hj hx)
  refine ⟨g,le_antisymm ?_ (major _ (interior_subset ha)),major⟩
  apply le_of_pow_le_pow_left₀ hj.ne' (show 0 ≤ root K a from Real.rpow_nonneg measureReal_nonneg _)
  rw [show root K a ^ j = mass K a from Real.rpow_inv_natCast_pow measureReal_nonneg hj.ne']
  exact top.2.2

theorem normal (cv : Convex ℝ K) (hk : IsCompact K) (hj : 0 < j) {a : Space k}
    (ha : a ∈ interior (base K)) (ma : 0 < mass K a) :
    ∃ h : Space k →ᵃ[ℝ] ℝ, h a = 1 ∧ (∀ x ∈ base K, 0 ≤ h x) ∧
      volume.real K ≤ mass K a * ∫ x in base K, h x ^ j := by
  obtain ⟨g,e,bd⟩ := support cv hk hj ha
  have pos : 0 < root K a := Real.rpow_pos_of_pos ma _
  let h := (root K a)⁻¹ • g
  have nonneg (x) : 0 ≤ root K x := Real.rpow_nonneg measureReal_nonneg _
  have power (x) : root K x ^ j = mass K x :=
    Real.rpow_inv_natCast_pow measureReal_nonneg hj.ne'
  have nn (x) (hx : x ∈ base K) : 0 ≤ h x :=
    mul_nonneg (inv_nonneg.mpr pos.le) ((nonneg x).trans (bd x hx))
  refine ⟨h,?_,nn,?_⟩
  · change (root K a)⁻¹ * g a = 1
    rw [e,inv_mul_cancel₀ pos.ne']
  rw [fubini hk,← integral_const_mul]
  have bc := hk.image continuous_fst
  have ct : Continuous (fun x => mass K a * h x ^ j) :=
    continuous_const.mul (h.continuous_of_finiteDimensional.pow _)
  apply setIntegral_mono_on (bounded_mass hk) (ct.continuousOn.integrableOn_compact bc)
    bc.measurableSet
  intro x hx
  change mass K x ≤ mass K a * (h x)^j
  rw [← power,← power,← mul_pow]
  apply pow_le_pow_left₀ (nonneg x)
  change _ ≤ root K a * ((root K a)⁻¹ * g x)
  rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  exact bd x hx

end Hollow.Marked
assert_kernel_only Hollow.Marked.compact
assert_kernel_only Hollow.Marked.upper
assert_kernel_only Hollow.Marked.measurable
assert_kernel_only Hollow.Marked.fubini
assert_kernel_only Hollow.Marked.bounded_mass
assert_kernel_only Hollow.Marked.solid_base
assert_kernel_only Hollow.Marked.solid_convex
assert_kernel_only Hollow.Marked.root_solid
assert_kernel_only Hollow.Marked.solid_compact
assert_kernel_only Hollow.Marked.support
assert_kernel_only Hollow.Marked.normal
#print axioms Hollow.Marked.normal
