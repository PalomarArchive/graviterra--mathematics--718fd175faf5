module

public import TetraStereo.HollowDiameterCells
public import TetraStereo.HollowChordRadius

@[expose] public section

/-! Liu–Tang–Tao–Zhang, Lemma 3.3, volume estimates.  Instead of
using a continuous torus sum theorem, pass to a prime grid, apply a
cyclic sumset argument on lines through a prescribed base point, and
average over the direction. No Lipschitz or boundary estimate is needed. -/
open Set MeasureTheory Filter Topology
open scoped Pointwise
noncomputable section
namespace Hollow.Diameter

variable {d j : ℕ} {K : Set (Space d)} {L T s t : ℝ}

/-- Lengths are measured in units of the chosen integral vector.
Bounding all nonzero vectors handles the primitive directions too. -/
def Bound (K : Set (Space d)) (L : ℝ) : Prop :=
  ∀ v ∈ Lattice d, v ≠ 0 → ∀ r : ℝ, r • v ∈ K - K → r ≤ L

def chart (K : Set (Space d)) (s : ℝ) (z : Space d) :=
  z +ᵥ (s • K)

theorem chart_mass (hs : 0 < s) (z : Space d) :
    volume.real (chart K s z) = s ^ d * volume.real K := by
  change volume.real ((fun x => z+x) '' (s • K)) = _
  rw [measureReal_def, image_add_left, measure_preimage_add,
    volume.addHaar_smul_of_nonneg hs.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
  simp [Space,measureReal_def]

theorem separated (bound : Bound K L) (ht : 0 < t) (h : t * L < 1) (z : Space d) :
    Separated (chart K t z) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  simp only [vadd_eq_add,add_sub_add_left_eq_sub,← smul_sub]
  intro grid
  by_contra ne
  have nz : t • (x-y) ≠ 0 := by
    intro e
    rw [smul_sub] at e
    exact ne (congrArg (z + ·) (sub_eq_zero.mp e))
  have b := bound _ grid nz t⁻¹ (by
    rw [inv_smul_smul₀ ht.ne']
    exact sub_mem_sub hx hy)
  exact h.not_ge ((mul_le_mul_of_nonneg_left b ht.le).trans_eq' (by field_simp))

theorem margin (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hs : 0 < s) (hst : s < t) (z : Space d) :
    ∃ w : Space d, ∃ ε > 0, Margin (chart K s w) (chart K t z) ε := by
  obtain ⟨x,hx⟩ := full
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hp := sub_pos.mpr hst
  have tp := hs.trans hst
  refine ⟨z+(t-s) • x, (t-s)*δ/2,by positivity,?_⟩
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩ y hy
  let e := y-(z+(t-s) • x+s • a)
  let b := x+(t-s)⁻¹ • e
  have he : ‖e‖ ≤ (t-s)*δ/2 := hy
  have hb : b ∈ K := by
    apply hδ
    rw [Metric.mem_ball,dist_eq_norm,show b-x = (t-s)⁻¹ • e by unfold b; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp]
    linarith [mul_pos hp hd]
  have hm := cv hb ha (div_nonneg hp.le tp.le) (div_nonneg hs.le tp.le)
    (by rw [← add_div,sub_add_cancel,div_self tp.ne'])
  refine ⟨_,⟨_,hm,rfl⟩,?_⟩
  simp only [vadd_eq_add,smul_add,smul_smul,mul_div_cancel₀ _ tp.ne']
  unfold b
  rw [smul_add,smul_inv_smul₀ hp.ne']
  unfold e
  abel

theorem final_scale (tp : 0 < T) {v : ℝ}
    (small : ∀ s : ℝ, 0 < s → s < 1/T → s ^ d * v ≤ 1) :
    v ≤ T ^ d := by
  have qp := div_pos zero_lt_one tp
  have tend : Tendsto (fun s : ℝ => s ^ d * v) (𝓝[<] (1/T)) (𝓝 ((1/T)^d*v)) :=
    (show Continuous (fun s : ℝ => s ^ d * v) by fun_prop).continuousWithinAt
  have b : (1/T)^d*v ≤ 1 := by
    apply le_of_tendsto tend
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds qp)] with s ht hs
    exact small s hs ht
  rw [one_div, inv_pow, inv_mul_le_iff₀ (pow_pos tp _),mul_one] at b
  exact b

theorem volume_bound (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (bound : Bound K L) (lp : 0 < L) : volume.real K ≤ L^d := by
  refine final_scale lp (fun s hs sl => ?_)
  obtain ⟨t,st,tl⟩ := exists_between sl
  obtain ⟨w,ε,ep,ma⟩ := margin cv full hs st 0
  rw [← chart_mass hs w]
  exact packing (separated bound (hs.trans st) ((lt_div_iff₀ lp).mp tl) _) ep ma

theorem torus (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (bound : Bound K L) (lp : 0 < L) (le : L ≤ T) (hj : 0 < j)
    (count : (j:ℝ) ≤ Chord.radius (Lattice d) K * T) :
    (j:ℝ) * volume.real K ≤ T^d := by
  have tp := lp.trans_le le
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  refine final_scale tp (fun s hs sl => ?_)
  obtain ⟨t,st,tl⟩ := exists_between sl
  have ht := hs.trans st
  have ht' := (lt_div_iff₀ tp).mp tl
  have rlt : (j:ℝ)*t < Chord.radius (Lattice d) K := by
    apply (mul_lt_mul_iff_left₀ tp).mp
    rw [mul_assoc]
    exact (mul_lt_of_lt_one_right jp ht').trans_le count
  have miss : ∃ z : Space d, ∀ x ∈ K, z + ((j:ℝ)*t) • x ∉ Lattice d := by
    by_contra! h
    exact rlt.not_ge (Chord.radius_le ⟨mul_pos jp ht,h⟩)
  obtain ⟨z,hz⟩ := miss
  let a := (j:ℝ)⁻¹ • z
  obtain ⟨w,ε,ep,ma⟩ := margin cv full hs st a
  rw [mul_left_comm,← chart_mass hs w]
  have sep := separated bound ht ((mul_le_mul_of_nonneg_left le ht.le).trans_lt ht') a
  refine packing_sum sep ep ma ((cv.smul _).vadd _) hj ?_
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change (j:ℝ) • (a + t • x) ∉ Lattice d
  rw [smul_add,show (j:ℝ) • a = z from smul_inv_smul₀ jp.ne' z,smul_smul]
  exact hz x hx

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.chart_mass
assert_kernel_only Hollow.Diameter.separated
assert_kernel_only Hollow.Diameter.margin
assert_kernel_only Hollow.Diameter.volume_bound
assert_kernel_only Hollow.Diameter.torus
#print axioms Hollow.Diameter.volume_bound
#print axioms Hollow.Diameter.torus
