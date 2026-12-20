module

public import TetraStereo.HollowEquivalence

@[expose] public section

/-! Lifting a base chart to an affine lattice equivalence. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter Simplex
variable {k : ℕ} {P : Set (Space (k+1))} {K : Set (Space k × Space 1)}
    {B : Space k →ᵃ[ℝ] Space k} {l u : Space k →ᵃ[ℝ] ℝ}

theorem vertical_inclusion (cv : Convex ℝ K)
    (row : ∀ x ∈ base K, fibre K x = {t | t 0 ∈ Icc (l x) (u x)} ∧ mass K x = u x-l x)
    (ap : B 0 ∈ base K) (top : u (B 0) - l (B 0) = f 1 k)
    (rest : ∀ i : Fin k, B (Pi.single i (↑(f 1 i.val + 1 : ℕ):ℝ)) ∈ base K) :
    vertical k B l '' exampleBody 1 k ⊆ K := by
  have low (x : Space k) (hx : x ∈ base K) : l x ≤ u x :=
    sub_nonneg.mp (le_trans (show 0 ≤ mass K x from measureReal_nonneg) (row x hx).2.le)
  unfold exampleBody
  rw [← hull _ (axes_pos zero_lt_one k), (vertical k B l).image_convexHull]
  apply convexHull_min _ cv
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  rw [vertical_apply]
  let w := vertex (axes 1 k) j
  change (fun _ => l (B (tailMap k w)) + w 0) ∈ fibre K (B (tailMap k w))
  unfold w
  cases j with
  | none =>
    simp only [vertex,map_zero]
    rw [(row _ ap).1]
    exact ⟨le_of_eq (add_zero _).symm,by simpa using low _ ap⟩
  | some i =>
    cases i using Fin.cases with
    | zero =>
      have t : tailMap k (vertex (axes 1 k) (some 0)) = 0 := by
        ext j; simp [tailMap,vertex,eq_comm]
      rw [t,(row _ ap).1]
      change l (B 0) + vertex (axes 1 k) (some 0) 0 ∈ Icc _ _
      simp only [vertex,ite_true,axes,Fin.cons_zero]
      exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
    | succ i =>
      have t : tailMap k (vertex (axes 1 k) (some i.succ)) =
          Pi.single i (↑(f 1 i.val + 1 : ℕ):ℝ) := by
        ext j; simp [tailMap,vertex,axes,Shear.L,Pi.single_apply,eq_comm]
      have z : vertex (axes 1 k) (some i.succ) 0 = 0 := by simp [vertex]
      rw [t,z,add_zero,(row _ (rest i)).1]
      exact ⟨le_rfl,low _ (rest i)⟩

theorem lift_example (p : MaximalPoly 1 P)
    {b : Space (k+1)} (hb : b ∈ Diameter.Lattice (k+1))
    (e : Space (k+1) ≃ₗ[ℝ] (Space k × Space 1))
    (grid : e '' Diameter.Lattice (k+1) = Lattice k ×ˢ Lattice 1)
    (ke : K = e '' move P b)
    (sur : Function.Surjective B) (lat : B '' Lattice k = Lattice k)
    (li : ∀ x ∈ Lattice k, ∃ z : ℤ, l x = z)
    (sub : vertical k B l '' exampleBody 1 k ⊆ K) :
    Standard P := by
  let F := vertical k B l
  let A := (AffineEquiv.constVAdd ℝ (Space (k+1)) b).toAffineMap.comp
    (e.symm.toLinearMap.toAffineMap.comp F)
  have ev (x) : A x = b + e.symm (F x) := rfl
  have on (x) : ∃ w, F w = e (x - b) := by
    obtain ⟨y,eq⟩ := sur (e (x-b)).1
    exact ⟨_,vertical_onto _ _ _ (e (x-b)).2 _ eq⟩
  have inv (x w) (h : F w = e (x - b)) : A w = x := by
    rw [ev,h,LinearEquiv.symm_apply_apply]
    abel
  have vg : F '' Diameter.Lattice (k+1) = e '' Diameter.Lattice (k+1) := (vertical_grid lat li).trans grid.symm
  apply standard_of_inclusion p A
  · intro x
    obtain ⟨w,hw⟩ := on x
    exact ⟨w,inv x w hw⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz,h⟩ := show F x ∈ e '' Diameter.Lattice (k+1) by rw [← vg]; exact mem_image_of_mem _ hx
      rw [ev,← h,LinearEquiv.symm_apply_apply]
      exact lattice_add hb hz
    intro x hx
    obtain ⟨w,hw,eq⟩ := show e (x-b) ∈ F '' Diameter.Lattice (k+1) by
      rw [vg]
      exact mem_image_of_mem _ (lattice_sub hx hb)
    exact ⟨w,hw,inv _ _ eq⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,⟨y,hy,rfl⟩,he⟩ := show F x ∈ e '' move P b by rw [← ke]; exact sub (mem_image_of_mem _ hx)
  rwa [inv y x he.symm]

end Hollow.Marked
assert_kernel_only Hollow.Marked.vertical_inclusion
assert_kernel_only Hollow.Marked.lift_example
#print axioms Hollow.Marked.lift_example
