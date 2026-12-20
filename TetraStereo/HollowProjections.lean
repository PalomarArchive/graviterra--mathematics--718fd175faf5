module

public import TetraStereo.HollowPlaneReflection
public import TetraStereo.HollowDiameterSplit

@[expose] public section

/-! Projections map the lattice onto the target lattice. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Diameter
open Chord
variable {n m j : ℕ} {K : Set (Space n)} {v L : ℝ}

def WidthAt (K : Set (Space n)) (v : ℝ) : Prop :=
  ∀ f : Space n →ₗ[ℝ] ℝ, f '' Lattice n = range Int.cast →
    ∃ a ∈ K, ∃ b ∈ K, v ≤ f b - f a

def Images (K : Set (Space n)) (j : ℕ) (A : ℝ) : Prop :=
  ∀ f : Space n →ₗ[ℝ] Space j, f '' Lattice n = Lattice j → A ≤ volume.real (f '' K)

theorem WidthAt.project (w : WidthAt K v) (g : Space n →ₗ[ℝ] Space m)
    (h : g '' Lattice n = Lattice m) : WidthAt (g '' K) v := by
  intro f hf
  have hg : (f.comp g) '' Lattice n = range Int.cast := by
    rw [← hf,← h,image_image]
    rfl
  obtain ⟨a,ha,b,hb,p⟩ := w _ hg
  exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,p⟩

theorem Images.project {A : ℝ} (w : Images K j A) (g : Space n →ₗ[ℝ] Space m)
    (h : g '' Lattice n = Lattice m) : Images (g '' K) j A := by
  intro f hf
  rw [image_image]
  apply w (f.comp g)
  rw [← hf,← h,image_image]
  rfl

def realPlane : (Space 1 × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 0,p.2)
  invFun p := (fun _ => p.1,p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    exact funext fun i => congrArg p.1 (Subsingleton.elim _ _)
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realPlane_mass (S : Set (Space 1 × ℝ)) : volume (realPlane '' S) = volume S := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have p : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume)
  have eq : realPlane '' S = e.symm ⁻¹' S := by
    change e '' S = e.symm ⁻¹' S
    exact e.image_eq_preimage_symm S
  rw [eq,(p.symm _).measure_preimage_equiv]

theorem realPlane_hollow {S : Set (Space 1 × ℝ)}
    (hol : Disjoint (Chord.grid (Lattice 1)) (interior S)) :
    Disjoint (Chord.grid {x : ℝ | ∃ k : ℤ, x = k}) (interior (realPlane '' S)) := by
  have eq : realPlane '' interior S = interior (realPlane '' S) :=
    realPlane.toContinuousLinearEquiv.toHomeomorph.image_interior S
  rw [← eq,disjoint_left]
  rintro _ g ⟨x,hx,rfl⟩
  obtain ⟨⟨z,hz⟩,h⟩ := g
  apply disjoint_left.mp hol _ hx
  refine ⟨⟨fun _ => z,funext fun i => ?_⟩,h⟩
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact hz.symm

theorem planar {S : Set (Space 2)} (hk : IsCompact S) (cv : Convex ℝ S)
    (full : (interior S).Nonempty) (hol : Disjoint (Lattice 2) (interior S))
    (w : WidthAt S v) (pv : 1 < v) (vu : v ≤ 2) : 2*(v-1)*volume.real S ≤ v^2 := by
  obtain ⟨e,l,B,h⟩ := split (n := 1) hk cv full hol
  have mass : volume.real (realPlane '' B) = volume.real S := by
    rw [measureReal_def,realPlane_mass,h.mass]
    rfl
  obtain ⟨x,u,hu,hu'⟩ := h.attained
  have attained : x 0 ∈ level (realPlane '' B) l :=
    ⟨u,⟨_,hu,rfl⟩,⟨_,hu',rfl⟩⟩
  have ih : realPlane '' interior B = interior (realPlane '' B) :=
    realPlane.toContinuousLinearEquiv.toHomeomorph.image_interior B
  have c := h.compact.image realPlane.toContinuousLinearEquiv.continuous
  rw [← mass]
  apply plane_test (h.convex.linear_image realPlane.toLinearMap) c
    (ih ▸ h.full.image realPlane) (realPlane_hollow h.hollow) attained _ pv vu
  · obtain ⟨g,gb,gl⟩ := h.projection
    have wi := w.project g gl
    rw [gb] at wi
    have eq : (LinearMap.proj (0 : Fin 1) : Space 1 →ₗ[ℝ] ℝ) '' Lattice 1 = range Int.cast := by
      ext t
      constructor
      · rintro ⟨_,⟨z,rfl⟩,rfl⟩
        exact ⟨z 0,rfl⟩
      · rintro ⟨z,rfl⟩
        exact ⟨_,⟨fun _ => z,rfl⟩,rfl⟩
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,gap⟩ := wi _ eq
    unfold width
    rw [level_zero]
    have co := c.image continuous_fst
    exact gap.trans (sub_le_sub (le_csSup co.bddAbove ⟨_,mem_image_of_mem realPlane hb,rfl⟩)
      (csInf_le co.bddBelow ⟨_,mem_image_of_mem realPlane ha,rfl⟩))
  · change l ≤ 2 → 2 * volume.real (realPlane '' B) ≤ 2^2
    rw [mass]
    exact fun hle => reflection cv full hol h.bound hle le_rfl

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.WidthAt.project
assert_kernel_only Hollow.Diameter.Images.project
assert_kernel_only Hollow.Diameter.realPlane_mass
assert_kernel_only Hollow.Diameter.realPlane_hollow
assert_kernel_only Hollow.Diameter.planar
#print axioms Hollow.Diameter.planar
