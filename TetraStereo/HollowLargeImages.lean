module

public import TetraStereo.HollowScale

@[expose] public section

/-! Strict volume bound when every proper image is large.
For ranks 1, 2, 3 the thresholds are stated in rounded lattice units.
There is no integrality assumption on the original convex body, and
no assumption on its Fine interior or on hollowness of projections. -/
noncomputable section
open Set MeasureTheory
namespace Hollow
open Diameter Integral Integral.Descent

theorem three_strict {P : Set (Space 3)} (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice 3) (interior P))
    (w : WidthAt P 3) (area : Images P 2 (7/2)) : volume.real P < 6 := by
  obtain ⟨L,b⟩ := Body.exists_length (by decide) hk cv full
  have p := scaled_three b w area (by norm_num : (3:ℝ)/5 < 1) (Available.unit hol)
  have z := three_bound ((p.slice (by norm_num)).coarse (by norm_num) le_rfl)
    (B := 6) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using z

theorem four_strict {P : Set (Space 4)} (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice 4) (interior P))
    (w : WidthAt P 3) (area : Images P 2 (7/2)) (r : Images P 3 (43/6)) :
    volume.real P < 71 := by
  obtain ⟨L,b⟩ := Body.exists_length (by decide) hk cv full
  have p := scaled_four b w area r zero_lt_one (Available.unit hol)
  simpa using Clipped.four (p.at_scale.final b.positive (by norm_num))

/-- No large-projection counterexample exists, even for a general compact
convex body with the same lower bounds on lattice images. -/
theorem large_images_strict {d : ℕ} {P : Set (Space d)} (hd : 3 ≤ d)
    (hk : IsCompact P) (cv : Convex ℝ P) (full : (interior P).Nonempty)
    (hol : Disjoint (Lattice d) (interior P)) (w : WidthAt P 3) (area : Images P 2 (7/2))
    (r : 4 ≤ d → Images P 3 (43/6)) (large : LargeImages P) :
    (d.factorial : ℝ) * volume.real P < (f 1 (d-1) : ℝ)^2 := by
  rcases hd.eq_or_lt with eq | hi
  · subst d
    have v := three_strict hk cv full hol w area
    norm_num [f,Nat.factorial]
    linarith only [v]
  have base := r hi
  rcases (show 4 ≤ d from hi).eq_or_lt with eq | h5
  · subst d
    have v := four_strict hk cv full hol w area base
    norm_num [f,Nat.factorial]
    linarith only [v]
  refine high_rank h5 hk cv full hol large ?_ ?_ ?_
  · rintro _ ⟨g,rfl,hg⟩
    exact base g hg
  · rintro _ ⟨g,rfl,hg⟩ L b s sl _ av
    exact scaled_three b (w.project g hg) (area.project g hg) sl av
  · rintro _ ⟨g,rfl,hg⟩ L b av
    exact scaled_four b (w.project g hg) (area.project g hg) (base.project g hg)
      (by norm_num) av

end Hollow
assert_kernel_only Hollow.three_strict
assert_kernel_only Hollow.four_strict
assert_kernel_only Hollow.large_images_strict
#print axioms Hollow.three_strict
#print axioms Hollow.four_strict
#print axioms Hollow.large_images_strict
