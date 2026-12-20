module

public import TetraStereo.HollowWideSection
public import TetraStereo.HollowSplitGrid

@[expose] public section

/-! Appending a lattice quotient to a split chart gives a genuine
higher-dimensional lattice quotient with exactly the same mass. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k d : ℕ} {P : Set (Space (k+d))}

theorem chart_extensions (e : Space (k+d) ≃ₗ[ℝ] (Space k × Space d))
    (grid : e '' Diameter.Lattice (k+d) = Lattice k ×ˢ Lattice d)
    (higher : ∀ j, k < j → j < k+d → ∀ u : Space (k+d) →ₗ[ℝ] Space j,
      u '' Diameter.Lattice (k+d) = Lattice j →
      (f 1 j:ℝ) < (j.factorial:ℝ)*volume.real (u '' P)) :
    LargeExtensions (e '' P) (f 1 k) := by
  intro i ip lt u hu
  let v : (Space k × Space d) →ₗ[ℝ] (Space k × Space i) := LinearMap.id.prodMap u
  let w := (cut k i).symm.toLinearMap.comp (v.comp e.toLinearMap)
  have im (S : Set (Space (k+d))) :
      w '' S = cutMeas k i ⁻¹' (v '' (e '' S)) := by
    rw [←MeasurableEquiv.image_symm,image_image,image_image]
    rfl
  have gt : v '' (Lattice k ×ˢ Lattice d) = Lattice k ×ˢ Lattice i := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨hx,show u y ∈ Lattice i by rw [←hu]; exact mem_image_of_mem _ hy⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨z,hz,ez⟩ := show y ∈ u '' Lattice d by rw [hu]; exact hy
    exact ⟨(x,z),⟨hx,hz⟩,Prod.ext rfl ez⟩
  have onto : w '' Diameter.Lattice (k+d) = Diameter.Lattice (k+i) := by
    rw [im,grid,gt]
    exact Set.ext fun x => cut_grid (k:=k) (d:=i) x
  have high := higher (k+i) (by omega) (by omega) w onto
  rw [im,measureReal_def,(cut_preserves k i).measure_preimage_equiv] at high
  rw [compose]
  exact high

end Hollow.Marked
assert_kernel_only Hollow.Marked.chart_extensions
#print axioms Hollow.Marked.chart_extensions
