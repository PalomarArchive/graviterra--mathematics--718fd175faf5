module

public import TetraStereo.HollowConcreteLevels
public import TetraStereo.HollowDiameterPeak

@[expose] public section

/-! Planar area by unit chords and reflection. A long chord forces
the width across its direction to be less than two. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Chord
open Simplex Diameter
variable {K : Set (ℝ × ℝ)} {x L v : ℝ}

theorem horizontal (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hh : Disjoint (grid {x : ℝ | ∃ k : ℤ, x = k}) (interior K))
    (hl : 1 < L) (hL : x ∈ level K L) {a b : ℝ}
    (ha : a ∈ Prod.fst '' K) (hb : b ∈ Prod.fst '' K) :
    (1-1/L)*(b-a) ≤ 1 := by
  have hol := hollow_level hK hi hL hl hh
  let u := (1-1/L)*a + (1/L)*x
  let w := (1-1/L)*b + (1/L)*x
  have hu : u ∈ level K 1 := homothety hK ha hL (zero_lt_one.trans hl) zero_le_one hl.le
  have hw : w ∈ level K 1 := homothety hK hb hL (zero_lt_one.trans hl) zero_le_one hl.le
  have sub : Ioo u w ⊆ interior (level K 1) :=
    interior_maximal (Ioo_subset_Icc_self.trans ((level_convex hK).ordConnected.out hu hw)) isOpen_Ioo
  by_contra! e
  have z : 1 < w-u := by unfold w u; linarith only [e]
  exact Set.disjoint_left.mp hol
    (show (⌊u⌋:ℝ)+1 ∈ {y : ℝ | ∃ k : ℤ, y = k} from ⟨⌊u⌋+1,by simp⟩)
    (sub ⟨Int.lt_floor_add_one _,by linarith only [z,Int.floor_le u]⟩)

theorem plane_test (hK : Convex ℝ K) (hk : IsCompact K) (hi : (interior K).Nonempty)
    (hh : Disjoint (grid {x : ℝ | ∃ k : ℤ, x = k}) (interior K))
    (hL : x ∈ level K L) (short : L ≤ 2 → 2 * volume.real K ≤ 2^2)
    (pv : 1 < v) (vu : v ≤ 2) (vw : v ≤ width K 0) :
    2*(v-1)*volume.real K ≤ v^2 := by
  rcases le_or_gt L 2 with le|gt
  · linarith only [sq_nonneg (v-2),mul_le_mul_of_nonneg_left (short le) (sub_nonneg.mpr pv.le)]
  have c := compact_level hk 0
  have n : (level K 0).Nonempty := by
    rw [level_zero]
    exact (hi.mono interior_subset).image _
  have hiw : width K 0 ≤ 2 := by
    have r := horizontal hK hi hh (by linarith : 1 < L) hL
      (level_zero ▸ c.sInf_mem n) (level_zero ▸ c.sSup_mem n)
    have aux : 1/2 ≤ 1-1/L := by
      have : 0 < L := by linarith
      field_simp
      linarith
    have pos := csInf_le c.bddBelow (c.sSup_mem n)
    rw [← level_zero] at r
    unfold width
    linarith only [r,mul_le_mul_of_nonneg_right aux (sub_nonneg.mpr pos)]
  have wp := pv.trans_le vw
  have le := (le_div_iff₀ (by linarith : 0 < 2*(width K 0-1))).mp (planar_area hK hk hi hh wp hiw)
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr wp)).mp
  have p : 0 ≤ v+width K 0-v*width K 0 := by
    linarith only [mul_nonneg (sub_nonneg.mpr vu) (sub_nonneg.mpr wp.le),hiw]
  linarith only [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr pv.le),
    mul_nonneg (sub_nonneg.mpr vw) p]

end Hollow.Chord
assert_kernel_only Hollow.Chord.horizontal
assert_kernel_only Hollow.Chord.plane_test
#print axioms Hollow.Chord.plane_test
