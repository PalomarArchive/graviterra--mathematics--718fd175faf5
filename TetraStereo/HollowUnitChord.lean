module

public import TetraStereo.HollowProjections
public import TetraStereo.HollowDiameterFlag

@[expose] public section

/-! Lower bounds inherited by the actual unit-chord set. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Diameter
open Chord
variable {n j : ℕ} {K : Set (Space (n+1))} {e : Auto (n+1)}
    {B : Set (Space n × ℝ)} {L R w A : ℝ} (h : Split K e L B)
include h

theorem Split.le (bd : Bound K R) : L ≤ R := by
  obtain ⟨x,u,a,b⟩ := h.attained
  rw [h.image] at a b
  have lat : (0,1) ∈ Chord.grid (Lattice n) := ⟨⟨0,by ext; simp⟩,1,by simp⟩
  refine adapted_bound h.integral bd _ lat (by simp) L ⟨_,b,_,a,?_⟩
  ext <;> simp

theorem Split.unit_full (hl : 1 < L) : (interior (level B 1)).Nonempty := by
  obtain ⟨⟨y,w⟩,hw⟩ := h.full
  obtain ⟨x,u,hu,hv⟩ := h.attained
  have lp := h.pos
  have rp := sub_pos.mpr ((div_lt_one lp).mpr hl)
  have qp := (div_pos zero_lt_one lp).le
  have a := h.convex.combo_interior_self_mem_interior hw hu rp qp (sub_add_cancel _ _)
  have b := h.convex.combo_interior_self_mem_interior hw hv rp qp (sub_add_cancel _ _)
  rw [level_interior h.convex h.full (show x ∈ level B L from ⟨u,hu,hv⟩) zero_le_one hl]
  refine ⟨_,(1-1/L)*w + 1/L*u,a,?_⟩
  rw [show (1-1/L)*w+1/L*u+1 = (1-1/L)*w+1/L*(u+L) by field_simp; ring]
  exact b

theorem Split.unit_width (hl : 1 < L) (p : WidthAt K w) :
    WidthAt (level B 1) ((1-1/L)*w) := by
  obtain ⟨x,hx⟩ := h.attained
  obtain ⟨g,gb,gl⟩ := h.projection
  have wi := p.project g gl
  rw [gb] at wi
  intro f hf
  obtain ⟨a,ha,b,hb,le⟩ := wi f hf
  refine ⟨_,homothety h.convex ha hx h.pos zero_le_one hl.le,
    _,homothety h.convex hb hx h.pos zero_le_one hl.le,?_⟩
  simp only [map_add,map_smul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ((div_le_one h.pos).mpr hl.le))]

theorem Split.unit_images (hl : 1 < L) (p : Images K j A) :
    Images (level B 1) j ((1-1/L)^j*A) := by
  obtain ⟨x,hx⟩ := h.attained
  obtain ⟨g,gb,gl⟩ := h.projection
  have wi := p.project g gl
  rw [gb] at wi
  intro f hf
  let q := 1-1/L
  have qp : 0 ≤ q := sub_nonneg.mpr ((div_le_one h.pos).mpr hl.le)
  have sub : AffineMap.homothety (f x) q '' (f '' (Prod.fst '' B)) ⊆ f '' (level B 1) := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    refine ⟨_,homothety h.convex ha hx h.pos zero_le_one hl.le,?_⟩
    rw [map_add,map_smul,map_smul,AffineMap.homothety_apply]
    change _ = q • (f a - f x) + f x
    unfold q
    rw [smul_sub,sub_smul,one_smul,sub_smul,one_smul]
    abel
  have le := measureReal_mono (μ := volume) sub
    ((compact_all h.compact 1).image f.continuous_of_finiteDimensional).measure_lt_top.ne
  rw [measureReal_def,Measure.addHaar_image_homothety,abs_of_nonneg (pow_nonneg qp _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg qp _),
    show Module.finrank ℝ (Space j) = j by simp [Space]] at le
  exact (mul_le_mul_of_nonneg_left (wi f hf) (pow_nonneg qp _)).trans le

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.Split.le
assert_kernel_only Hollow.Diameter.Split.unit_full
assert_kernel_only Hollow.Diameter.Split.unit_width
assert_kernel_only Hollow.Diameter.Split.unit_images
#print axioms Hollow.Diameter.Split.unit_images
