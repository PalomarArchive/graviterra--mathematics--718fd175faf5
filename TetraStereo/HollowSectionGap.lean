module

public import TetraStereo.HollowTightProjection
public import TetraStereo.HollowPivot
public import TetraStereo.HollowContactSimplex
public import TetraStereo.HollowMarkedInterior

@[expose] public section

/-! Denominator gap for an actual vertical extremum, with no
spanning simplex, active vertex list or barycentric data assumed. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter

theorem upper_gap {k : ℕ} {S : Set (Space k × ℝ)} (fs : S.Finite)
    (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ ∃ z : ℤ, p.2 = z)
    {Q : Set (Space k)} (qe : Q = Prod.fst '' convexHull ℝ S)
    (hi : (0 : Space k) ∈ interior Q) {r : ℤ}
    (available : ∃ y : ℝ, (0,y) ∈ convexHull ℝ S ∧ (r : ℝ) < y) :
    ∃ t : ℝ, (0,t) ∈ convexHull ℝ S ∧
      (r : ℝ) + 1 / ((k.factorial:ℝ)*volume.real Q) ≤ t := by
  have q : Q = convexHull ℝ (Prod.fst '' S) := by
    rw [qe]
    exact (LinearMap.fst ℝ (Space k) ℝ).image_convexHull S
  have hk := fs.isCompact_convexHull ℝ
  obtain ⟨g,hg,bd⟩ := Roof.ceiling hk (convex_convexHull ℝ S) (qe ▸ hi)
  obtain ⟨y,hy,ry⟩ := available
  have lt : (r:ℝ) < g 0 := ry.trans_le (bd _ hy)
  obtain ⟨b,eq,maj,_,sp⟩ := pivot fs q hi g (fun p hp => bd _ (subset_convexHull ℝ S hp))
  have top : ((0 : Space k),b 0) ∈ convexHull ℝ S := by rwa [eq]
  have z := Roof.tight_projection maj top rfl
  have cc : Convex ℝ Q := q.symm ▸ convex_convexHull ℝ _
  have cp : IsCompact Q := by rw [qe]; exact hk.image continuous_fst
  refine ⟨b 0,top,marked_projected_bound cc cp sp z (fun p hp => lat p hp.1)
    ?_ b (fun _ hp => hp.2) r (lt.trans_eq eq.symm)⟩
  rintro _ ⟨p,hp,rfl⟩
  rw [qe]
  exact mem_image_of_mem _ (subset_convexHull ℝ S hp.1)

variable {k j : ℕ} {S : Set (Space k × Space j)} {K : Set (Space k × Space j)}
  (fs : S.Finite) (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ p.2 ∈ Lattice j)
  (ke : K = convexHull ℝ S) (hi : (0:Space k) ∈ interior (base K))

include fs lat ke hi in
theorem fibre_gap (f : Space j →ₗ[ℝ] ℝ) (hf : ∀ x ∈ Lattice j, ∃ z : ℤ, f x = z)
    {r : ℤ} (ex : ∃ x ∈ fibre K 0, (r:ℝ) < f x) :
    ∃ y ∈ fibre K 0, (r:ℝ) + 1/((k.factorial:ℝ)*volume.real (base K)) ≤ f y := by
  let u := (LinearMap.fst ℝ (Space k) (Space j)).prod
    (f.comp (LinearMap.snd ℝ (Space k) (Space j)))
  have image : convexHull ℝ (u '' S) = u '' K := by rw [ke,u.image_convexHull]
  have lattice : ∀ p ∈ u '' S, p.1 ∈ Lattice k ∧ ∃ z : ℤ, p.2 = z := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(lat p hp).1,hf p.2 (lat p hp).2⟩
  have q : base K = Prod.fst '' convexHull ℝ (u '' S) := by rw [image,image_image];rfl
  obtain ⟨x,hx,le⟩ := ex
  obtain ⟨t,ht,bd⟩ := upper_gap (fs.image u) lattice q hi (r:=r)
    ⟨f x,by rw [image];exact ⟨(0,x),hx,rfl⟩,le⟩
  rw [image] at ht
  obtain ⟨⟨a,b⟩,mem,eq⟩ := ht
  change (a,f b) = ((0:Space k),t) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨b,mem,bd⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.upper_gap
assert_kernel_only Hollow.Marked.fibre_gap
#print axioms Hollow.Marked.fibre_gap
