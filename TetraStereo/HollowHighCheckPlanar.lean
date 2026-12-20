module

public import TetraStereo.HollowHighCheckBounds
public import TetraStereo.HollowScale

@[expose] public section

/-! Wide central sections. A single final planar test suffices. -/
open Set MeasureTheory
namespace Hollow.HighCheck
open Diameter Hollow.Integral.Descent

theorem rank_three {Q : Set (Space 3)} {L D : ℝ} (b : Body Q L)
    (h : 6 ≤ D) (w : WidthAt Q (1+2/D))
    (large : 11*D^2 ≤ volume.real Q) (cube : D^3 ≤ 2*volume.real Q)
    (base : ∀ S : Set (Space 2), Image Q S → (D+1)^2 ≤ 2*D*volume.real S)
    (av : Available (Lattice 3) Q (1-1/(8*D))) : False := by
  obtain ⟨S,⟨c⟩,k,r⟩ := b.step (by decide)
  obtain ⟨f,hf,hl⟩ := c.image
  have ws := w.project f hl
  rw [hf] at ws
  refine exclude h b.positive measureReal_nonneg large cube (base S c.image)
    (Diameter.volume_bound b.convex b.full b.bound b.positive)
    (c.cylinder b.bound b.convex b.compact b.positive) ?_
  intro s sp su vp vu
  obtain ⟨z,hol⟩ := available_chart (c.contract b.convex b.full b.positive av sp su) sp
  have sc := scale_body r sp z
  have pl := planar sc.compact sc.convex sc.full hol (ws.scale sp z) vp vu
  rw [chart_mass sp] at pl
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos sp)).mp
  linarith only [pl]

theorem rank_two {Q : Set (Space 2)} {D : ℝ} (hc : IsCompact Q) (cv : Convex ℝ Q)
    (full : (interior Q).Nonempty) (hol : Disjoint (Lattice 2) (interior Q))
    (h : 6 ≤ D) (w : WidthAt Q (1+2/D))
    (base : (D+1)^2 ≤ 2*D*volume.real Q) : False := by
  have dp : 0 < D := by linarith
  have p := planar hc cv full hol w (by field_simp; linarith) (by field_simp; linarith)
  field_simp at p
  linarith only [p,base,h,sq_nonneg (D-6)]

end Hollow.HighCheck
assert_kernel_only Hollow.HighCheck.rank_three
#print axioms Hollow.HighCheck.rank_three
assert_kernel_only Hollow.HighCheck.rank_two
#print axioms Hollow.HighCheck.rank_two
