module

public import TetraStereo.HollowIntegralVolume

@[expose] public section

/-! A geometric reduction at unit lattice spacing. In any dimension ≥2,
reaching the conjectured maximum forces a small proper lattice image.
For maximal polytopes that image contains an interior lattice point. -/
open Set MeasureTheory
namespace Hollow
open Diameter Simplex
variable {d : ℕ} {P : Set (Space d)}

/-- The strict branch requires no maximality and no Fine interior assumption. -/
theorem strict_of_no_small_image (hd : 2 ≤ d) (p : LatticePolytope P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice d) (interior P))
    (no : NoSmallImage P) :
    (d.factorial:ℝ)*volume.real P < (f 1 (d-1):ℝ)^2 := by
  have w := no.width p full hd
  rcases hd.eq_or_lt with eq | hi
  · subst d
    exact (integer_plane p full hol w).elim
  refine large_images_strict hi p.compact p.convex full hol w ?_ ?_ ?_
  · intro g onto
    have jump := no.jump p (by decide : 1 ≤ 2) hi g onto
    norm_num [f,Nat.factorial] at jump
    linarith only [jump]
  · intro le g onto
    have jump := no.jump p (by decide : 1 ≤ 3) le g onto
    norm_num [f,Nat.factorial] at jump
    linarith only [jump]
  rintro i pos lt _ ⟨g,rfl,onto⟩
  exact no i (by omega) lt g onto

/-- The projected body and image lattice are concrete. The section point is
obtained from lattice maximality, without a real maximality hypothesis. -/
theorem averkov_reduction (hd : 2 ≤ d) (p : MaximalPoly 1 P)
    (big : (f 1 (d-1):ℝ)^2 ≤ (d.factorial:ℝ)*volume.real P) :
    ∃ j, 1 ≤ j ∧ j < d ∧ ∃ g : Space d →ₗ[ℝ] Space j,
      g '' Lattice d = Lattice j ∧ LatticePolytope (g '' P) ∧
      (j.factorial:ℝ)*volume.real (g '' P) ≤ (f 1 j:ℝ) ∧
      ∃ z ∈ Lattice j, z ∈ interior (g '' P) := by
  have hol : Disjoint (Lattice d) (interior P) := by
    exact Set.disjoint_left.mpr fun z hz => by simpa using p.2.2.1 z hz
  have ex : ¬ NoSmallImage P :=
    fun bad => (strict_of_no_small_image hd p.1 p.2.1 hol bad).not_ge big
  unfold NoSmallImage at ex
  push Not at ex
  obtain ⟨j,hj,lt,g,onto,le⟩ := ex
  obtain ⟨z,hz,inside⟩ := p.projection g onto lt
  exact ⟨j,hj,lt,g,onto,lattice_image p.1 g onto,le,z,hz,by simpa using inside⟩

end Hollow
assert_kernel_only Hollow.strict_of_no_small_image
assert_kernel_only Hollow.averkov_reduction
#print axioms Hollow.strict_of_no_small_image
#print axioms Hollow.averkov_reduction
