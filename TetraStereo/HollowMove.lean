module

public import TetraStereo.HollowCenter

@[expose] public section

/-! Lattice translations, including backward transport of a higher mark. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {n i : ℕ} {P : Set (Space n)} {z : Space n}

def move (P : Set (Space n)) (z : Space n) := (fun x => x - z) '' P

theorem move_vol (P : Set (Space n)) (z : Space n) : volume.real (move P z) = volume.real P := by
  simp only [move,measureReal_def,sub_eq_add_neg,image_add_right,measure_preimage_add_right]

theorem move_image (u : Space n →ₗ[ℝ] Space i) (P : Set (Space n)) (z : Space n) :
    u '' move P z = move (u '' P) (u z) := by
  simp only [move,image_image,map_sub]

theorem move_interior (P : Set (Space n)) (z : Space n) :
    interior (move P z) = move (interior P) z := by
  simp only [move,sub_eq_add_neg]
  exact ((Homeomorph.addRight (-z)).image_interior P).symm

theorem move_poly (p : Simplex.LatticePolytope P) (hz : z ∈ Lattice n) :
    Simplex.LatticePolytope (move P z) := by
  obtain ⟨S,fs,ls,eq⟩ := p
  refine ⟨move S z,fs.image _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Simplex.lattice_sub (ls hx) hz
  let e := (AffineEquiv.constVAdd ℝ (Space n) (-z)).toAffineMap
  have a (T : Set (Space n)) : move T z = e '' T := by
    simp only [move,sub_eq_add_neg,add_comm _ (-z)]
    rfl
  rw [a,a,← e.image_convexHull,eq]

theorem move_hollow (p : Simplex.MaximalPoly 1 P) (hz : z ∈ Lattice n) :
    Disjoint (Lattice n) (interior (move P z)) := by
  rw [move_interior,disjoint_left]
  rintro _ hx ⟨y,hy,rfl⟩
  have h : y ∈ Lattice n := by simpa [Simplex.lattice] using Simplex.lattice_add hx hz
  exact (show y ∉ interior P by simpa using p.2.2.1 y h) hy

theorem move_back (hz : z ∈ Lattice n) (r : HasRank (move P z) i) : HasRank P i := by
  obtain ⟨ip,lt,u,hu,a,e⟩ := r
  rw [move_image] at e
  have net : -u z ∈ Lattice i := by
    have hz' : -z ∈ Lattice n := by
      simpa [Simplex.lattice] using Simplex.lattice_sub (show (0:Space n) ∈ Lattice n from ⟨0,by ext; simp⟩) hz
    rw [← hu,← map_neg]
    exact mem_image_of_mem _ hz'
  refine ⟨ip,lt,u,hu,a - -u z,?_⟩
  simpa only [move,image_image,sub_neg_eq_add,sub_add_cancel,image_id'] using e.sub net

end Hollow.Marked
assert_kernel_only Hollow.Marked.move_vol
assert_kernel_only Hollow.Marked.move_image
assert_kernel_only Hollow.Marked.move_interior
assert_kernel_only Hollow.Marked.move_poly
assert_kernel_only Hollow.Marked.move_hollow
assert_kernel_only Hollow.Marked.move_back
#print axioms Hollow.Marked.move_back
