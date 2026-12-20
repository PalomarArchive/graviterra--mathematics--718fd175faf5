module

public import TetraStereo.HollowAttainment
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! Lattice maximality forces an actual interior lattice point in every
proper quotient. The section and kernel vector are constructed from
surjectivity on the integral lattice alone. -/
noncomputable section
namespace Hollow.Simplex
open Set
variable {d r u : ℕ}

def basis (i : Fin d) : Vec d := fun j => if i = j then 1 else 0

theorem basis_mem (i : Fin d) : basis i ∈ lattice d := by
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  ext j
  simp [basis]

theorem lattice_add {x y : Vec d} (hx : x ∈ lattice d) (hy : y ∈ lattice d) :
    x + y ∈ lattice d := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨z+w,by ext; simp⟩

theorem lattice_sub {x y : Vec d} (hx : x ∈ lattice d) (hy : y ∈ lattice d) :
    x - y ∈ lattice d := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨z-w,by ext; simp⟩

def liftAlong (v : Fin r → Vec d) : Vec r →ₗ[ℝ] Vec d where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem split_lattice (π : Vec d →ₗ[ℝ] Vec r) (onto : π '' lattice d = lattice r) :
    ∃ σ : Vec r →ₗ[ℝ] Vec d, (∀ y, π (σ y) = y) ∧ MapsTo σ (lattice r) (lattice d) := by
  have h : ∀ i, ∃ z : Fin d → ℤ, π (fun j => (z j : ℝ)) = basis i := by
    intro i
    have h := basis_mem i
    rw [← onto] at h
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := h
    exact ⟨z,hz⟩
  choose z hz using h
  let v : Fin r → Vec d := fun i j => ↑(z i j)
  refine ⟨liftAlong v,?_,?_⟩
  · intro y
    change π (∑ i, y i • v i) = y
    rw [map_sum]
    simp only [map_smul,show ∀ i, π (v i) = basis i from hz]
    exact (pi_eq_sum_univ y).symm
  · rintro _ ⟨x,rfl⟩
    refine ⟨fun j => ∑ i, x i * z i j, ?_⟩
    ext j
    simp [liftAlong,Finset.sum_apply,v]

theorem proper_kernel (π : Vec d →ₗ[ℝ] Vec r) (onto : π '' lattice d = lattice r)
    (lt : r < d) : ∃ v ∈ lattice d, π v = 0 ∧ v ≠ 0 := by
  obtain ⟨σ,inv,lat⟩ := split_lattice π onto
  by_contra! h
  have left : ∀ i, σ (π (basis i)) = basis i := by
    intro i
    have hx : π (basis i) ∈ lattice r := onto ▸ mem_image_of_mem π (basis_mem i)
    exact sub_eq_zero.mp (h _ (lattice_sub (lat hx) (basis_mem i)) (by rw [map_sub,inv,sub_self]))
  have le : Function.LeftInverse σ π := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    change σ (π (∑ i, x i • basis i)) = x
    simp only [map_sum,map_smul,left]
    exact (pi_eq_sum_univ x).symm
  have he := LinearMap.finrank_le_finrank_of_injective le.injective
  simp only [Vec,Module.finrank_pi,Fintype.card_fin] at he
  exact lt.not_ge he

theorem LatticePolytope.convex {P : Set (Vec d)} (h : LatticePolytope P) : Convex ℝ P := by
  obtain ⟨S,_,_,rfl⟩ := h
  exact convex_convexHull ℝ S

theorem LatticePolytope.compact {P : Set (Vec d)} (h : LatticePolytope P) : IsCompact P := by
  obtain ⟨S,fs,_,rfl⟩ := h
  exact fs.isCompact_convexHull ℝ

theorem MaximalPoly.saturated {P : Set (Vec d)} (h : MaximalPoly u P)
    {K : Set (Vec d)} (hc : Convex ℝ K) (ha : Avoids u K) (sub : P ⊆ K) :
    K ∩ lattice d ⊆ P := by
  obtain ⟨⟨S,fs,zs,rfl⟩,_,_,maxi⟩ := h
  rintro y ⟨hy,hz⟩
  let Y := insert y S
  have sy : S ⊆ Y := subset_insert y S
  have cy : convexHull ℝ Y ⊆ K :=
    convexHull_min (insert_subset hy ((subset_convexHull ℝ S).trans sub)) hc
  have ay : Avoids u (convexHull ℝ Y) :=
    fun z hz hin => ha z hz (interior_mono cy hin)
  have eq := maxi _ ⟨Y,fs.insert _,insert_subset hz zs,rfl⟩ ay (convexHull_mono sy)
  rw [← eq]
  exact subset_convexHull ℝ Y (mem_insert _ _)

theorem MaximalPoly.project_image {P : Set (Vec d)} (h : MaximalPoly u P)
    (π : Vec d →ₗ[ℝ] Vec r) (onto : Function.Surjective π)
    {v : Vec d} (hv : v ∈ lattice d) (hk : π v = 0) (nz : v ≠ 0) :
    ∃ z ∈ lattice d, (u : ℝ) • π z ∈ interior (π '' P) := by
  have ho := π.isOpenMap_of_finiteDimensional onto
  by_contra! miss
  let K := π ⁻¹' (π '' P)
  have avoid : Avoids u K := by
    intro z hz hi
    apply miss _ hz
    rw [← map_smul]
    exact ho.interior_preimage_subset_preimage_interior hi
  have sat := h.saturated ((h.1.convex.linear_image π).linear_preimage π) avoid
    (subset_preimage_image π P)
  have mov : P ⊆ (fun x => x + v) ⁻¹' P := by
    obtain ⟨S,_,zs,e⟩ := h.1
    subst P
    apply convexHull_min _ ((convex_convexHull ℝ S).translate_preimage_left v)
    intro x hx
    refine sat ⟨?_,lattice_add (zs hx) hv⟩
    exact ⟨x,subset_convexHull ℝ S hx, by rw [map_add,hk,add_zero]⟩
  have ex : ∃ i, v i ≠ 0 := by
    by_contra! ne
    exact nz (funext ne)
  obtain ⟨i,hi⟩ := ex
  obtain ⟨x,hx,hm⟩ := h.1.compact.exists_isMaxOn (h.2.1.mono interior_subset)
    (show ContinuousOn (fun y : Vec d => y i * v i) P from
      ((continuous_apply i).mul continuous_const).continuousOn)
  have le : (x i + v i) * v i ≤ x i * v i := hm (mov hx)
  nlinarith [sq_pos_of_ne_zero hi]

theorem MaximalPoly.projection {P : Set (Vec d)} (h : MaximalPoly u P)
    (π : Vec d →ₗ[ℝ] Vec r) (onto : π '' lattice d = lattice r) (lt : r < d) :
    ∃ z ∈ lattice r, (u : ℝ) • z ∈ interior (π '' P) := by
  obtain ⟨σ,hr,_⟩ := split_lattice π onto
  obtain ⟨v,hv,hk,nz⟩ := proper_kernel π onto lt
  obtain ⟨z,hz,hp⟩ := h.project_image π (fun y => ⟨σ y,hr y⟩) hv hk nz
  exact ⟨π z,onto ▸ mem_image_of_mem π hz,hp⟩

end Hollow.Simplex

assert_kernel_only Hollow.Simplex.split_lattice
assert_kernel_only Hollow.Simplex.proper_kernel
assert_kernel_only Hollow.Simplex.MaximalPoly.saturated
assert_kernel_only Hollow.Simplex.MaximalPoly.project_image
assert_kernel_only Hollow.Simplex.MaximalPoly.projection
#print axioms Hollow.Simplex.MaximalPoly.projection
