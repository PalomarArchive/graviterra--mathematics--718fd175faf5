module

public import TetraStereo.HollowIntegerPlane
public import TetraStereo.HollowLargeImages

@[expose] public section

/-! Lattice projections in normalized volume coordinates. -/
noncomputable section
open Set MeasureTheory
namespace Hollow
open Diameter Simplex
variable {d j : ℕ} {P : Set (Space d)}

def NoSmallImage (P : Set (Space d)) : Prop :=
  ∀ i, 1 ≤ i → i < d → ∀ g : Space d →ₗ[ℝ] Space i, g '' Lattice d = Lattice i →
    (f 1 i : ℝ) < (i.factorial:ℝ) * volume.real (g '' P)

theorem lattice_image (p : LatticePolytope P) (g : Space d →ₗ[ℝ] Space j)
    (onto : g '' Lattice d = Lattice j) : LatticePolytope (g '' P) := by
  obtain ⟨S,fs,zs,rfl⟩ := p
  refine ⟨g '' S,fs.image _,?_,(g.image_convexHull _).symm⟩
  exact (image_mono zs).trans onto.le

theorem NoSmallImage.width (h : NoSmallImage P) (p : LatticePolytope P)
    (hi : (interior P).Nonempty) (hd : 2 ≤ d) : WidthAt P 3 := by
  intro l hl
  let g : Space d →ₗ[ℝ] Space 1 := LinearMap.pi (fun _ => l)
  have onto : g '' Lattice d = Lattice 1 := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := (show l x ∈ range Int.cast by rw [← hl]; exact mem_image_of_mem _ hx)
      exact ⟨fun _ => n,funext fun _ => hn⟩
    rintro ⟨z,rfl⟩
    obtain ⟨x,hx,he⟩ := (show (z 0:ℝ) ∈ l '' Lattice d from hl.symm ▸ mem_range_self _)
    exact ⟨x,hx,funext fun i => by rw [Subsingleton.elim i (0 : Fin 1)];exact he⟩
  have vol := h 1 le_rfl hd g onto
  norm_num [f,Nat.factorial] at vol
  have hn := hi.mono interior_subset
  have ct := l.continuous_of_finiteDimensional
  obtain ⟨a,ha,lo⟩ := p.compact.exists_isMinOn hn ct.continuousOn
  obtain ⟨b,hb,up⟩ := p.compact.exists_isMaxOn hn ct.continuousOn
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have sub : g '' P ⊆ e ⁻¹' Icc (l a) (l b) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨lo hy,up hy⟩
  have m : volume (e ⁻¹' Icc (l a) (l b)) = volume (Icc (l a) (l b)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_equiv _
  have le := measureReal_mono sub (show volume (e ⁻¹' Icc (l a) (l b)) ≠ ⊤ by rw [m]; exact isCompact_Icc.measure_lt_top.ne)
  have id : volume.real (e ⁻¹' Icc (l a) (l b)) = l b-l a := by
    rw [measureReal_def,m,← measureReal_def,Real.volume_real_Icc_of_le (up ha)]
  rw [id] at le
  obtain ⟨u,⟨hu,zu⟩,v,⟨hv,zv⟩,gap⟩ := lattice_pair p l ha hb
  obtain ⟨r,hr⟩ := (show l u ∈ range Int.cast by rw [← hl];exact mem_image_of_mem _ zu)
  obtain ⟨s,hs⟩ := (show l v ∈ range Int.cast by rw [← hl];exact mem_image_of_mem _ zv)
  refine ⟨u,hu,v,hv,?_⟩
  have bound := (vol.trans_le le).trans_le gap
  rw [← hr,← hs] at bound ⊢
  have lt : (2:ℝ) < (s:ℝ)-r := by linarith only [bound]
  have below : 2 < s-r := by exact_mod_cast lt
  exact_mod_cast (show 3 ≤ s-r by omega)

end Hollow
assert_kernel_only Hollow.lattice_image
assert_kernel_only Hollow.NoSmallImage.width
#print axioms Hollow.NoSmallImage.width
