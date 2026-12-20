module

public import TetraStereo.HollowAverkovBound

@[expose] public section

/-! Equivalence to the coordinate simplex from its lifted vertices.
Maximality of the example avoids assuming a polyhedral presentation of P. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k : ℕ}

def Standard (P : Set (Space (k+1))) : Prop :=
  ∃ A : Space (k+1) ≃ᵃ[ℝ] Space (k+1),
    A '' Diameter.Lattice (k+1) = Diameter.Lattice (k+1) ∧
    A '' Simplex.exampleBody 1 k = P

theorem standard_of_inclusion {P : Set (Space (k+1))} (p : Simplex.MaximalPoly 1 P)
    (A : Space (k+1) →ᵃ[ℝ] Space (k+1))
    (sur : Function.Surjective A) (lat : A '' Diameter.Lattice (k+1) = Diameter.Lattice (k+1))
    (sub : A '' Simplex.exampleBody 1 k ⊆ P) :
    Standard P := by
  have lin : Function.Surjective A.linear := by
    intro y
    obtain ⟨x,hx⟩ := sur (y + A 0)
    exact ⟨x-0,(A.linear_apply_vsub x 0).trans (by rw [hx]; exact add_sub_cancel_right _ _)⟩
  have inj : Function.Injective A := by
    intro x y eq
    apply sub_eq_zero.mp
    apply (LinearMap.injective_iff_surjective.mpr lin)
    rw [map_zero]
    exact (A.linear_apply_vsub x y).trans (by rw [eq]; exact sub_self _)
  have op : IsOpenMap A := by
    have eq : ⇑A = (Homeomorph.addRight (A 0)) ∘ A.linear := by
      funext x
      change A x = A.linear x + A 0
      rw [show A.linear x = A x - A 0 by simpa using A.linear_apply_vsub x 0,sub_add_cancel]
    rw [eq]
    exact (Homeomorph.addRight (A 0)).isOpenMap.comp (A.linear.isOpenMap_of_finiteDimensional lin)
  have avoid : Simplex.Avoids 1 (A ⁻¹' P) := by
    intro z hz
    simp only [Nat.cast_one,one_smul]
    intro hi
    have az : A z ∈ Diameter.Lattice (k+1) := by rw [← lat]; exact mem_image_of_mem _ hz
    have im := op.image_interior_subset (A ⁻¹' P) (mem_image_of_mem A hi)
    rw [image_preimage_eq P sur] at im
    exact (show A z ∉ interior P by simpa using p.2.2.1 _ az) im
  have pre := (Simplex.attainment (u := 1) zero_lt_one k).2.1 (A ⁻¹' P)
    (p.1.convex.affine_preimage A) avoid (image_subset_iff.mp sub)
  refine ⟨AffineEquiv.ofBijective (φ := A) ⟨inj,sur⟩,lat,?_⟩
  change A '' _ = P
  rw [← pre,image_preimage_eq P sur]

def tailMap (k : ℕ) : Space (k+1) →ₗ[ℝ] Space k := LinearMap.pi fun i => LinearMap.proj i.succ

def vertical (k : ℕ) (B : Space k →ᵃ[ℝ] Space k) (l : Space k →ᵃ[ℝ] ℝ) :
    Space (k+1) →ᵃ[ℝ] (Space k × Space 1) :=
  let F := B.comp (tailMap k).toAffineMap
  let C : ℝ →ₗ[ℝ] Space 1 := LinearMap.pi fun _ => LinearMap.id
  let t : Space (k+1) →ₗ[ℝ] ℝ := LinearMap.proj 0
  F.prod (C.toAffineMap.comp (l.comp F + t.toAffineMap))

theorem vertical_apply (B : Space k →ᵃ[ℝ] Space k) (l : Space k →ᵃ[ℝ] ℝ)
    (x : Space (k+1)) :
    vertical k B l x = (B (tailMap k x),fun _ => l (B (tailMap k x)) + x 0) := rfl

theorem vertical_onto (B : Space k →ᵃ[ℝ] Space k) (l : Space k →ᵃ[ℝ] ℝ)
    (x : Space k) (t : Space 1) (y : Space k) (eq : B y = x) :
    vertical k B l (Fin.cons (t 0-l x) y) = (x,t) := by
  have tail : tailMap k (Fin.cons (t 0-l x) y) = y := by
    ext i
    simp [tailMap]
  rw [vertical_apply,tail,eq,Fin.cons_zero,add_sub_cancel]
  exact Prod.ext rfl (funext fun i => congrArg t (Subsingleton.elim _ _))

end Hollow.Marked
assert_kernel_only Hollow.Marked.standard_of_inclusion
assert_kernel_only Hollow.Marked.vertical_apply
assert_kernel_only Hollow.Marked.vertical_onto
#print axioms Hollow.Marked.standard_of_inclusion

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {B : Space k →ᵃ[ℝ] Space k} {l : Space k →ᵃ[ℝ] ℝ}

theorem vertical_grid (lat : B '' Lattice k = Lattice k)
    (li : ∀ x ∈ Lattice k, ∃ z : ℤ, l x = z) :
    vertical k B l '' Diameter.Lattice (k+1) = Lattice k ×ˢ Lattice 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,⟨a,rfl⟩,rfl⟩
    let w : Space k := fun i => (a i.succ:ℝ)
    have bw : B w ∈ Lattice k := by
      rw [← lat]
      exact mem_image_of_mem B (show w ∈ Lattice k from ⟨fun i => a i.succ,rfl⟩)
    obtain ⟨z,hz⟩ := li _ bw
    refine ⟨bw,fun _ => z + a 0,?_⟩
    change (fun _ : Fin 1 => ((z + a 0:ℤ):ℝ)) = (fun _ => l (B w) + a 0)
    simp [hz]
  rintro ⟨x,t⟩ ⟨hx,⟨a,rfl⟩⟩
  obtain ⟨z,hz⟩ := li _ hx
  obtain ⟨y,⟨b,rfl⟩,eq⟩ := show x ∈ B '' Lattice k by rwa [lat]
  refine ⟨_,⟨Fin.cons (a 0-z) b,?_⟩,vertical_onto _ _ _ _ _ eq⟩
  ext i
  cases i using Fin.cases <;> simp [hz]

end Hollow.Marked
assert_kernel_only Hollow.Marked.vertical_grid
