module

public import TetraStereo.HollowHalfGeometry

@[expose] public section

/-! The local width-two estimates with all geometric hypotheses exposed. -/
open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Half
open Diameter Chord Hollow.Integral.Clipped

variable {d : ℕ} {K : Set (Space d)} {s x a u M : ℝ}

theorem chart_full (full : (interior K).Nonempty) (sp : 0 < s) (z : Space d) :
    (interior (Diameter.chart K s z)).Nonempty := by
  unfold Diameter.chart
  rw [interior_vadd,interior_smul₀ sp.ne']
  obtain ⟨p,hp⟩ := full
  exact ⟨_,_,⟨p,hp,rfl⟩,rfl⟩

theorem chart_bound (bd : Bound K x) (sp : 0 < s) (z : Space d) :
    Bound (Diameter.chart K s z) (s*x) := by
  rintro v hv nz r ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,_,⟨_,⟨q,hq,rfl⟩,rfl⟩,eq⟩
  change (z+s • p)-(z+s • q) = r • v at eq
  rw [add_sub_add_left_eq_sub,← smul_sub] at eq
  rw [← inv_mul_le_iff₀ sp]
  refine bd v hv nz _ ⟨p,hp,q,hq,?_⟩
  rw [← smul_smul,← eq,inv_smul_smul₀ sp.ne']

theorem rank_two {S : Set (Space 2)} (hk : IsCompact S) (cv : Convex ℝ S)
    (full : (interior S).Nonempty) (hol : Disjoint (Lattice 2) (interior S))
    (w : WidthAt S 2) : volume.real S ≤ 2 := by
  linarith only [planar hk cv full hol w (by norm_num) le_rfl]

theorem ceiling {S : Set (Space 2)} (hk : IsCompact S) (cv : Convex ℝ S)
    (full : (interior S).Nonempty) (w : WidthAt S 2) (area : 21/8 ≤ volume.real S) :
    Chord.radius (Lattice 2) S ≤ 37/42 := by
  by_contra! h
  let r := min (Chord.radius (Lattice 2) S) 1
  have rl : 37/42 < r := lt_min h (by norm_num)
  have rp : 0 < r := by linarith
  have ru : r ≤ 1 := min_le_right _ _
  obtain ⟨z,hz⟩ := (shrink_iff rp cv full).mpr (min_le_left _ _)
  have ch := chart_width w rp z
  have ck : IsCompact (Diameter.chart S r z) := (hk.smul r).vadd z
  have b := planar ck ((cv.smul r).vadd z) (chart_full full rp z) hz ch
    (by linarith) (by linarith)
  rw [chart_mass rp z] at b
  have nonneg : 0 ≤ 2*(r*2-1)*r^2 := by
    have aux : 0 < r*2-1 := by linarith
    positivity
  have pp : 0 < r^2 := by positivity
  linarith only [b,mul_le_mul_of_nonneg_left area nonneg,
    mul_lt_mul_of_pos_right rl pp]

/-- Quadratic comparison with a line checked at two endpoints. -/
theorem endpoints {l p q : ℝ} (le : p ≤ l) (hi : l ≤ q)
    (low : 2*(p-1)^2 < a*((2*a-1)*p-2*a)*M)
    (high : 2*(q-1)^2 < a*((2*a-1)*q-2*a)*M) :
    2*(l-1)^2 < a*((2*a-1)*l-2*a)*M := by
  rcases le.eq_or_lt with rfl|lt
  · exact low
  have hp := sub_pos.mpr lt
  have hq := sub_nonneg.mpr hi
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (le_trans lt.le hi) : 0 ≤ q-p)
  linarith only [mul_lt_mul_of_pos_left high hp,mul_le_mul_of_nonneg_left low.le hq,
    mul_nonneg (mul_nonneg hp.le hq) (sub_nonneg.mpr (lt.le.trans hi))]

theorem rank_three {S : Set (Space 3)} (hk : IsCompact S) (cv : Convex ℝ S)
    (full : (interior S).Nonempty) (w : WidthAt S 2)
    (large : 18 ≤ volume.real S) (bd : Bound S x)
    (ap : 9/10 ≤ a) (au : a ≤ 1) (avail : a ≤ Chord.radius (Lattice 3) S)
    (xu : x ≤ u)
    (low : 2*(3*a-1)^2 < a*((2*a-1)*(3*a)-2*a)*M)
    (high : 2*(a*u-1)^2 < a*((2*a-1)*(a*u)-2*a)*M) :
    volume.real S < M := by
  have pa : 0 < a := by linarith
  obtain ⟨z,hz⟩ := (shrink_iff pa cv full).mpr avail
  have ck : IsCompact (Diameter.chart S a z) := (hk.smul a).vadd z
  have cp := chart_full full pa z
  have cc : Convex ℝ (Diameter.chart S a z) := (cv.smul a).vadd z
  obtain ⟨e,l,B,h⟩ := Diameter.split (n:=2) ck cc cp hz
  have mass : volume.real B = a^3 * volume.real S := by
    rw [← chart_mass pa z,measureReal_def,measureReal_def,h.mass]
  have lp := h.pos
  have lower : 3*a ≤ l := by
    by_contra! lt
    have b := reflection cc cp hz h.bound lt.le (by linarith)
    rw [chart_mass pa z] at b
    linarith only [b,mul_le_mul_of_nonneg_left large (pow_pos pa 3).le,pow_pos pa 3]
  have upper : l ≤ a*u := (h.le (chart_bound bd pa z)).trans
    (mul_le_mul_of_nonneg_left xu pa.le)
  have ll : 5/2 ≤ l := by linarith
  have one : 1 < l := by linarith
  obtain ⟨b,hb⟩ := h.attained
  have vs : 0 < volume.real S := by linarith
  have base : 0 < volume.real (Prod.fst '' B) := by
    by_contra! bad
    have c := Chord.cylinder_bound h.convex h.compact lp.le h.hmax
    rw [mass] at c
    exact (mul_pos (pow_pos pa 3) vs).not_ge (c.trans (mul_nonpos_of_nonpos_of_nonneg bad lp.le))
  obtain ⟨c,cz,cu,_,cap⟩ := finite_integral (by decide : 0 < 2)
    h.convex h.compact one hb h.hmax base
  rw [integral_F,mass] at cap
  have massle := cap.trans (mul_le_mul_of_nonneg_left (linear_cap ll cz cu) measureReal_nonneg)
  let v := (1-1/l)*(a*2)
  have eq : v*l = 2*a*(l-1) := by unfold v; field_simp
  have pos : 0 < (2*a-1)*l-2*a := by
    linarith only [ap,au,mul_le_mul_of_nonneg_right ap lp.le,lower]
  have vp : 1 < v := by
    apply (mul_lt_mul_iff_left₀ lp).mp
    linarith only [eq,pos]
  have vu : v ≤ 2 := by
    apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [eq,mul_le_mul_of_nonneg_right au lp.le,pa]
  have area := planar (compact_all h.compact 1) (level_convex h.convex)
    (h.unit_full one) (hollow_level h.convex h.full hb one h.hollow)
    (h.unit_width one (chart_width w pa z)) vp vu
  have mix := (mul_le_mul_of_nonneg_left massle
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sub_nonneg.mpr vp.le)))
  have up : 2*(v-1)*(a^3*volume.real S) ≤ v^2*l :=
    mix.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right area lp.le)
  have top : 2*(v*l-l)*(a^3*volume.real S) ≤ (v*l)^2 := by
    linarith only [mul_le_mul_of_nonneg_right up lp.le]
  rw [eq] at top
  have key := endpoints lower upper low high
  by_contra! fail
  have cmp := key.trans_le (mul_le_mul_of_nonneg_left fail (mul_pos pa pos).le)
  linarith only [top,mul_lt_mul_of_pos_left cmp (pow_pos pa 2)]

end Hollow.Half
assert_kernel_only Hollow.Half.chart_full
assert_kernel_only Hollow.Half.chart_bound
assert_kernel_only Hollow.Half.rank_two
assert_kernel_only Hollow.Half.ceiling
assert_kernel_only Hollow.Half.endpoints
assert_kernel_only Hollow.Half.rank_three
#print axioms Hollow.Half.rank_three
