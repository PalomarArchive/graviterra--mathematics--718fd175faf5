module

public import TetraStereo.HollowIntegerSimplex
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Adding normalized lattice simplex volumes

The cells need cover only the interior of the ambient compact convex body.
Their boundaries may overlap. Each convex frontier is null, so the ordinary
volume equals the sum of the volumes of the cells with disjoint interiors.
-/
open Set MeasureTheory
namespace Hollow.Diameter
variable {d : ℕ} {K : Set (Space d)} {A : Set (Set (Space d))}

/-- Repeat vertices when the simplex has fewer than d+1 vertices. This lets
the determinant formula handle lower-dimensional cells as well. -/
theorem integer_independent_hull {T : Set (Space d)} (ft : T.Finite)
    (lat : T ⊆ Lattice d) (ai : AffineIndependent ℝ ((↑) : T → Space d)) :
    ∃ k : ℕ, (d.factorial : ℝ) * volume.real (convexHull ℝ T) = k := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ht
  · exact ⟨0,by simp⟩
  let : Fintype T := ft.fintype
  let : Nonempty T := ht.to_subtype
  have size : Fintype.card T ≤ Fintype.card (Fin (d+1)) := by
    rw [Fintype.card_fin]
    refine ai.card_le_finrank_succ.trans (Nat.succ_le_succ ?_)
    have h := (vectorSpan ℝ (range ((↑) : T → Space d))).finrank_le
    rwa [show Module.finrank ℝ (Space d) = d by simp [Space]] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let V : Fin (d+1) → Space d := fun i => (Function.invFun e i).val
  have eq : range V = T := by
    refine Subset.antisymm (range_subset_iff.mpr fun i => (Function.invFun e i).property) ?_
    intro x hx
    exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨x,hx⟩)⟩
  have v := integer_simplex V (fun i => lat (Function.invFun e i).property)
  rwa [eq] at v

/-- Finite additivity holds even when adjacent cells share faces and some
cells have empty interior. -/
theorem hull_mass_sum (hk : IsCompact K) (cv : Convex ℝ K) (fin : A.Finite)
    (disj : A.PairwiseDisjoint fun T => interior (convexHull ℝ T))
    (sub : ∀ T ∈ A, convexHull ℝ T ⊆ K) (cover : interior K ⊆ ⋃ T ∈ A, convexHull ℝ T) :
    volume.real K = ∑ T ∈ fin.toFinset, volume.real (convexHull ℝ T) := by
  have boundary {C : Set (Space d)} (hc : Convex ℝ C) : volume.real (interior C) = volume.real C :=
    measureReal_congr (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume))
  have top := hk.measure_lt_top (μ := volume)
  have small : ∀ T ∈ fin.toFinset, convexHull ℝ T ⊆ K :=
    fun T ht => sub T (fin.mem_toFinset.mp ht)
  apply le_antisymm
  · have inc : interior K ⊆ ⋃ T ∈ fin.toFinset, convexHull ℝ T := by
      simpa using cover
    have below : (⋃ T ∈ fin.toFinset, convexHull ℝ T) ⊆ K := iUnion₂_subset small
    rw [← boundary cv]
    exact (measureReal_mono inc (measure_ne_top_of_subset below top.ne)).trans
      (measureReal_biUnion_finset_le fin.toFinset (convexHull ℝ))
  have inside : ∀ T ∈ fin.toFinset, interior (convexHull ℝ T) ⊆ K :=
    fun T ht => interior_subset.trans (small T ht)
  have split : volume.real (⋃ T ∈ fin.toFinset, interior (convexHull ℝ T)) =
      ∑ T ∈ fin.toFinset, volume.real (interior (convexHull ℝ T)) :=
    measureReal_biUnion_finset (by rwa [fin.coe_toFinset])
      (fun _ _ => isOpen_interior.measurableSet)
      (fun T ht => measure_ne_top_of_subset (inside T ht) top.ne)
  simp_rw [boundary (convex_convexHull ℝ _)] at split
  rw [← split]
  exact measureReal_mono (iUnion₂_subset inside) top.ne

/-- A compact convex body covered in its interior by finitely many
interior-disjoint lattice simplices has integral normalized volume. -/
theorem mass_addition (hk : IsCompact K) (cv : Convex ℝ K) (fin : A.Finite)
    (disj : A.PairwiseDisjoint fun T => interior (convexHull ℝ T))
    (cells : ∀ T ∈ A, T.Finite ∧ T ⊆ Lattice d ∧ AffineIndependent ℝ ((↑) : T → Space d))
    (sub : ∀ T ∈ A, convexHull ℝ T ⊆ K) (cover : interior K ⊆ ⋃ T ∈ A, convexHull ℝ T) :
    ∃ k : ℕ, (d.factorial : ℝ) * volume.real K = k := by
  classical
  have integral (T : Set (Space d)) (h : T ∈ A) :
      ∃ k : ℕ, (d.factorial : ℝ) * volume.real (convexHull ℝ T) = k := by
    obtain ⟨ft,lat,ai⟩ := cells T h
    exact integer_independent_hull ft lat ai
  choose! k he using integral
  refine ⟨∑ T ∈ fin.toFinset, k T,?_⟩
  rw [hull_mass_sum hk cv fin disj sub cover,Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl fun T ht => he T (fin.mem_toFinset.mp ht)

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.integer_independent_hull
assert_kernel_only Hollow.Diameter.hull_mass_sum
assert_kernel_only Hollow.Diameter.mass_addition
#print axioms Hollow.Diameter.integer_independent_hull
#print axioms Hollow.Diameter.hull_mass_sum
#print axioms Hollow.Diameter.mass_addition
