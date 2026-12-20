module

public import TetraStereo.HollowAttainment
public import TetraStereo.HollowDiameterGrid

@[expose] public section

/-!
# Normalized volume of an arbitrary lattice simplex

Map the coordinate simplex by its edge matrix and translation.
The Haar change-of-variables formula includes singular maps, so these
statements do not need any independence or full-dimensionality hypothesis.
-/
noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace Hollow.Diameter
variable {n : ℕ}

def edgeMatrix (V : Fin (n+1) → Space n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => V j.succ i - V 0 i

theorem edge_vertex (V : Fin (n+1) → Space n) (j : Fin n) :
    Matrix.toLin' (edgeMatrix V) (Simplex.vertex 1 (some j)) = V j.succ - V 0 := by
  have eq : Simplex.vertex 1 (some j) = Pi.single j 1 := by
    ext i
    by_cases a : j = i
    · subst i; simp [Simplex.vertex]
    simp [Simplex.vertex,a,Ne.symm a]
  change (edgeMatrix V).mulVecLin (Simplex.vertex 1 (some j)) = _
  rw [eq,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

theorem edge_hull (V : Fin (n+1) → Space n) :
    convexHull ℝ (range V) =
      V 0 +ᵥ (Matrix.toLin' (edgeMatrix V) '' Simplex.region 1 1) := by
  let A := Matrix.toLin' (edgeMatrix V)
  have eq : range V = V 0 +ᵥ (A '' range (Simplex.vertex 1)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero =>
        exact ⟨_,⟨_,mem_range_self (f := Simplex.vertex 1) none,rfl⟩,
          by simp [Simplex.vertex]⟩
      | succ j =>
        exact ⟨_,⟨_,mem_range_self (f := Simplex.vertex 1) (some j),rfl⟩,
          by simp only [A,vadd_eq_add,edge_vertex,add_sub_cancel]⟩
    rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    cases i with
    | none => exact ⟨0,by simp [Simplex.vertex]⟩
    | some j => exact ⟨j.succ,by simp only [A,vadd_eq_add,edge_vertex,add_sub_cancel]⟩
  rw [eq,convexHull_vadd,← LinearMap.image_convexHull,Simplex.hull _ (by simp)]

theorem simplex_mass (V : Fin (n+1) → Space n) :
    (n.factorial : ℝ) * volume.real (convexHull ℝ (range V)) = |(edgeMatrix V).det| := by
  rw [edge_hull,measureReal_def]
  change _ * (volume ((fun x => V 0+x) ''
    ((edgeMatrix V).mulVecLin '' Simplex.region 1 1))).toReal = _
  rw [image_add_left,measure_preimage_add,volume.addHaar_image_linearMap,
    Matrix.det_mulVecLin,Simplex.volume_region _ (by simp) _ zero_le_one]
  simp only [Pi.one_apply, Finset.prod_const_one, one_pow, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / n.factorial)]
  field_simp

theorem integer_simplex (V : Fin (n+1) → Space n) (lat : ∀ i, V i ∈ Lattice n) :
    ∃ k : ℕ, (n.factorial : ℝ) * volume.real (convexHull ℝ (range V)) = k := by
  choose z hz using lat
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => z j.succ i - z 0 i
  have me : M.map (fun a => (a : ℝ)) = edgeMatrix V := by
    ext i j
    change ((z j.succ i - z 0 i : ℤ) : ℝ) = V j.succ i - V 0 i
    rw [Int.cast_sub]
    exact congrArg₂ (· - ·) (congrFun (hz j.succ) i) (congrFun (hz 0) i)
  refine ⟨M.det.natAbs,?_⟩
  rw [simplex_mass,← me,← Int.cast_det,Nat.cast_natAbs,Int.cast_abs]

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.edge_vertex
#print axioms Hollow.Diameter.edge_vertex
assert_kernel_only Hollow.Diameter.edge_hull
#print axioms Hollow.Diameter.edge_hull
assert_kernel_only Hollow.Diameter.simplex_mass
#print axioms Hollow.Diameter.simplex_mass
assert_kernel_only Hollow.Diameter.integer_simplex
#print axioms Hollow.Diameter.integer_simplex
