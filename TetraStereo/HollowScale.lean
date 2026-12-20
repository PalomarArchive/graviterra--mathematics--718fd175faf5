module

public import TetraStereo.HollowSmallRanks
public import TetraStereo.HollowDescentConclusion

@[expose] public section

/-! Transport of the diameter and the small image bounds to a hollow
translate of a homothetic copy. This is used even when the projected
body contains interior lattice points. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Diameter
open Hollow.Integral.Descent
variable {d j : ℕ} {P : Set (Space d)} {s L v A : ℝ} {z : Space d}

theorem WidthAt.scale (p : WidthAt P v) (sp : 0 < s) (z : Space d) :
    WidthAt (chart P s z) (v*s) := by
  intro f hf
  obtain ⟨a,ha,b,hb,le⟩ := p f hf
  refine ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,?_⟩
  simp only [vadd_eq_add,map_add,map_smul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right le sp.le]

theorem Images.scale (p : Images P j A) (sp : 0 < s) (z : Space d) :
    Images (chart P s z) j (s^j*A) := by
  intro f hf
  have eq : f '' chart P s z = chart (f '' P) s (f z) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,by simp⟩
    rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,by simp⟩
  rw [eq,chart_mass sp]
  exact mul_le_mul_of_nonneg_left (p f hf) (pow_nonneg sp.le _)

theorem scale_body (b : Body P L) (sp : 0 < s) (z : Space d) :
    Body (chart P s z) (s*L) := by
  refine ⟨(b.compact.smul s).vadd _,(b.convex.smul _).vadd _,?_,mul_pos sp b.positive,?_,?_⟩
  · unfold chart
    rw [interior_vadd,interior_smul₀ sp.ne']
    obtain ⟨x,hx⟩ := b.full
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩⟩
  · rintro v hv nz r ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,eq⟩
    simp only [vadd_eq_add,add_sub_add_left_eq_sub,← smul_sub] at eq
    rw [mul_comm,← div_le_iff₀ sp]
    apply b.bound v hv nz
    refine ⟨x,hx,y,hy,?_⟩
    apply (smul_right_injective _ sp.ne')
    change s • (x-y) = s • (r/s) • v
    rwa [smul_smul,mul_div_cancel₀ _ sp.ne']
  obtain ⟨v,hv,nz,x,hx,y,hy,eq⟩ := b.chord
  refine ⟨v,hv,nz,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
  simp only [vadd_eq_add,add_sub_add_left_eq_sub,← smul_sub,eq,smul_smul]

theorem available_chart (av : Available (Lattice d) P s) (sp : 0 < s) :
    ∃ z : Space d, Disjoint (Lattice d) (interior (chart P s z)) := by
  obtain ⟨z,hz⟩ := av
  refine ⟨z,?_⟩
  unfold chart
  rw [interior_vadd,interior_smul₀ sp.ne',disjoint_left]
  rintro _ lat ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact hz x hx lat

theorem scaled_three {Q : Set (Space 3)} (b : Body Q L)
    (w : WidthAt Q 3) (a : Images Q 2 (7/2)) (sl : 3/5 < s)
    (av : Available (Lattice 3) Q s) :
    Hollow.Integral.Clipped.Levels (s^3*volume.real Q) s (s*L) := by
  have sp : 0 < s := by linarith
  obtain ⟨z,hol⟩ := available_chart av sp
  have c := scale_body b sp z
  rw [← chart_mass sp z]
  exact rank_three c.compact c.convex c.full hol c.bound sl (w.scale sp z)
    (by rw [mul_comm (7/2 : ℝ)]; exact a.scale sp z)

theorem scaled_four {Q : Set (Space 4)} (b : Body Q L)
    (w : WidthAt Q 3) (a : Images Q 2 (7/2)) (r : Images Q 3 (43/6)) (sp : 0 < s)
    (av : Available (Lattice 4) Q s) :
    Hollow.Integral.Clipped.Levels4 (volume.real Q) L s := by
  obtain ⟨z,hol⟩ := available_chart av sp
  have c := scale_body b sp z
  exact rank_four c.compact c.convex c.full hol c.bound c.chord sp (chart_mass sp z) (w.scale sp z)
    (by rw [mul_comm (7/2 : ℝ)]; exact a.scale sp z) (r.scale sp z)

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.WidthAt.scale
assert_kernel_only Hollow.Diameter.Images.scale
assert_kernel_only Hollow.Diameter.scale_body
assert_kernel_only Hollow.Diameter.available_chart
assert_kernel_only Hollow.Diameter.scaled_three
assert_kernel_only Hollow.Diameter.scaled_four
#print axioms Hollow.Diameter.scaled_three
#print axioms Hollow.Diameter.scaled_four
