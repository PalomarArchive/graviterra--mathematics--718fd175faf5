module

public import TetraStereo.HollowUnitChord
public import TetraStereo.HollowDescentGeometry

@[expose] public section

/-! Actual rank-three and rank-four bodies yield the local estimates.
No bound for hollow planar sections or for a supporting line is assumed. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Diameter
open Chord Hollow.Integral.Clipped

theorem rank_three {K : Set (Space 3)} {s R : ℝ}
    (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice 3) (interior K)) (bd : Bound K R)
    (sp : 3/5 < s) (w : WidthAt K (3*s)) (area : Images K 2 (7/2*s^2)) :
    Levels (volume.real K) s R := by
  obtain ⟨e,l,B,h⟩ := split (n := 2) hk cv full hol
  obtain ⟨x,hx⟩ := h.attained
  obtain ⟨g,gb,gl⟩ := h.projection
  have mass : volume.real B = volume.real K := congrArg ENNReal.toReal h.mass
  rw [← mass]
  refine levels_three h.convex h.compact hx h.hmax (h.le bd) sp
    (gb ▸ area g gl) ?_ ?_
  · rw [mass]
    exact fun le => reflection cv full hol h.bound le (by norm_num)
  intro hl v vp vu val
  have width : WidthAt (level B 1) v := by
    have lp := h.pos
    have vle : v ≤ (1-1/l)*(3*s) := by field_simp; linarith only [val]
    intro f hf
    obtain ⟨a,ha,b,hb,le⟩ := h.unit_width hl w f hf
    exact ⟨a,ha,b,hb,vle.trans le⟩
  exact planar (compact_all h.compact 1) (level_convex h.convex) (h.unit_full hl)
    (hollow_level h.convex h.full hx hl h.hollow) width vp vu

theorem rank_four {K : Set (Space 4)} {m x Y : ℝ}
    (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice 4) (interior K)) (bd : Bound K (m*x))
    (peak : ∃ v ∈ Lattice 4, v ≠ 0 ∧ (m*x) • v ∈ K - K)
    (mp : 0 < m) (vol : volume.real K = m^4*Y)
    (w : WidthAt K (3*m)) (area : Images K 2 (7/2*m^2)) (base : Images K 3 (m^3*(43/6))) :
    Levels4 Y x m := by
  obtain ⟨e,l,B,h⟩ := split (n := 3) hk cv full hol
  obtain ⟨v,hv,nz,vp⟩ := peak
  have eq : l = m*x := le_antisymm (h.le bd) (h.bound v hv nz _ vp)
  subst l
  obtain ⟨z,hz⟩ := h.attained
  obtain ⟨g,gb,gl⟩ := h.projection
  have mass : volume.real B = volume.real K := congrArg ENNReal.toReal h.mass
  refine levels_four h.convex h.compact mp (mass.trans vol) hz h.hmax (gb ▸ base g gl) ?_ ?_
  · rw [mass]
    exact fun _ => reflection cv full hol h.bound
  intro large s sp sl
  have hl : 1 < m*x := by linarith
  have xp : 0 < x := pos_of_mul_pos_right h.pos mp.le
  have bound := level_bound h.convex h.pos h.attained h.lift 1
  rw [mul_one,max_eq_right (show m*x ≤ 2*(m*x)-2 by linarith)] at bound
  refine rank_three (compact_all h.compact 1) (level_convex h.convex) (h.unit_full hl)
    (hollow_level h.convex h.full hz hl h.hollow) bound sp ?_ ?_
  · intro f hf
    obtain ⟨a,ha,b,hb,le⟩ := h.unit_width hl w f hf
    refine ⟨a,ha,b,hb,le_trans ?_ le⟩
    rw [show (1-1/(m*x))*(3*m) = 3*(m-1/x) by field_simp]
    linarith only [sl]
  intro f hf
  have le := h.unit_images hl area f hf
  rw [show (1-1/(m*x))^2*(7/2*m^2) = 7/2*(m-1/x)^2 by field_simp] at le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ s) sl 2)
    (by norm_num : (0:ℝ) ≤ 7/2)).trans le

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.rank_three
assert_kernel_only Hollow.Diameter.rank_four
#print axioms Hollow.Diameter.rank_three
#print axioms Hollow.Diameter.rank_four
