module

public import TetraStereo.HollowContacts
public import TetraStereo.HollowMassAddition
public import TetraStereo.HollowLatticeImages

@[expose] public section

/-! Normalized lattice volume is integral in every dimension.
We use a regular subdivision, with a generic choice of heights. -/
noncomputable section
open Set MeasureTheory
namespace Hollow
open Diameter Simplex Roof
variable {d j : ℕ} {P : Set (Space d)}

theorem normalized_integer (p : LatticePolytope P) :
    ∃ k : ℕ, (d.factorial:ℝ)*volume.real P = k := by
  have co := p.compact
  have cv := p.convex
  obtain ⟨S,fs,lat,rfl⟩ := p
  obtain ⟨h,ind⟩ := generic_contacts fs
  have sub : ∀ T ∈ faces S h, T ⊆ S := by
    rintro _ ⟨_,_,rfl⟩ x hx
    exact hx.1
  have fin : (faces S h).Finite := fs.powerset.subset (fun _ ht => sub _ ht)
  refine mass_addition co cv fin (interiors S h) ?_ (fun T ht => convexHull_mono (sub T ht))
    (cover fs h)
  intro T ht
  refine ⟨fs.subset (sub T ht),(sub T ht).trans lat,?_⟩
  obtain ⟨g,_,rfl⟩ := ht
  exact ind g

theorem NoSmallImage.jump (h : NoSmallImage P) (p : LatticePolytope P)
    (pos : 1 ≤ j) (lt : j < d) (g : Space d →ₗ[ℝ] Space j)
    (onto : g '' Lattice d = Lattice j) :
    (f 1 j : ℝ)+1 ≤ (j.factorial:ℝ) * volume.real (g '' P) := by
  obtain ⟨k,hk⟩ := normalized_integer (lattice_image p g onto)
  have v := h j pos lt g onto
  rw [hk] at v ⊢
  have n : f 1 j < k := by exact_mod_cast v
  exact_mod_cast Nat.succ_le_of_lt n

end Hollow
assert_kernel_only Hollow.normalized_integer
assert_kernel_only Hollow.NoSmallImage.jump
#print axioms Hollow.normalized_integer
