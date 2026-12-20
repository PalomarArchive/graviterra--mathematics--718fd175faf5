module

public import TetraStereo.HollowIntegerSimplex

@[expose] public section

/-! A supporting affine height integral at a spanning lattice simplex has
denominator at most the normalized volume of any containing compact convex body.
The marked lattice point can lie outside the contact simplex. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix
namespace Hollow.Diameter
variable {n : ℕ}

theorem integral_edge_relation (V : Fin (n+1) → Space n) (lat : ∀ i, V i ∈ Lattice n)
    (o : Space n) (ho : o ∈ Lattice n) :
    ∃ b : Fin n → ℤ, ∃ m : ℤ, (m : ℝ) = (edgeMatrix V).det ∧
      ∑ i, (b i : ℝ) • (V i.succ - V 0) = (m : ℝ) • (o - V 0) := by
  choose z hz using lat
  obtain ⟨u, hu⟩ := ho
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => z j.succ i - z 0 i
  have me : M.map (fun a => (a : ℝ)) = edgeMatrix V := by
    ext i j
    change ((z j.succ i - z 0 i : ℤ) : ℝ) = V j.succ i - V 0 i
    rw [Int.cast_sub]
    exact congrArg₂ (· - ·) (congrFun (hz j.succ) i) (congrFun (hz 0) i)
  let b := M.adjugate *ᵥ (u - z 0)
  have h : M *ᵥ b = M.det • (u - z 0) := by
    unfold b
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨b,M.det,by rw [← me,← Int.cast_det],?_⟩
  ext j
  have d := congrFun h j
  simp only [Matrix.mulVec,dotProduct,M,Matrix.of_apply,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul] at d
  simp only [Finset.sum_apply, Pi.smul_apply,Pi.sub_apply,smul_eq_mul,←hu,←hz]
  simp_rw [mul_comm (b _ : ℝ)]
  exact_mod_cast d

theorem integral_height (V : Fin (n+1) → Space n) (lat : ∀ i, V i ∈ Lattice n)
    (o : Space n) (ho : o ∈ Lattice n) (f : Space n →ᵃ[ℝ] ℝ)
    (ht : ∀ i, ∃ k : ℤ, f (V i) = k) :
    ∃ m k : ℤ, (m : ℝ) = (edgeMatrix V).det ∧ (m : ℝ) * f o = k := by
  obtain ⟨b,m,hm,h⟩ := integral_edge_relation V lat o ho
  choose t H using ht
  have e (x y : Space n) : f.linear (x-y) = f x - f y := f.linear_apply_vsub x y
  have a := congrArg f.linear h
  simp only [map_sum,map_smul,e,smul_eq_mul,H] at a
  refine ⟨m,m*t 0 + ∑ i, b i * (t i.succ - t 0),hm,?_⟩
  push_cast
  rw [a]
  ring

theorem marked_height_bound {Q : Set (Space n)} (cv : Convex ℝ Q) (cp : IsCompact Q)
    (V : Fin (n+1) → Space n) (lat : ∀ i, V i ∈ Lattice n) (sub : ∀ i, V i ∈ Q)
    (full : (edgeMatrix V).det ≠ 0)
    (o : Space n) (ho : o ∈ Lattice n) (f : Space n →ᵃ[ℝ] ℝ)
    (ht : ∀ i, ∃ k : ℤ, f (V i) = k) (r : ℤ) (hr : (r : ℝ) < f o) :
    (r : ℝ) + 1 / ((n.factorial : ℝ) * volume.real Q) ≤ f o := by
  obtain ⟨m,k,hm,hk⟩ := integral_height V lat o ho f ht
  have a : |(m:ℝ)| ≤ (n.factorial : ℝ) * volume.real Q := by
    rw [hm,← simplex_mass]
    exact mul_le_mul_of_nonneg_left (measureReal_mono
      (convexHull_min (range_subset_iff.mpr sub) cv) cp.measure_lt_top.ne) (by positivity)
  have p : 0 < |(m:ℝ)| := abs_pos.mpr (hm ▸ full)
  have e : |(m:ℝ)| * (f o - r) = |((k-m*r:ℤ):ℝ)| := by
    rw [Int.cast_sub,Int.cast_mul,← hk,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hr)]
  have pos : (0:ℤ) < |k-m*r| := by
    have z := mul_pos p (sub_pos.mpr hr)
    rw [e] at z
    exact_mod_cast z
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (p.trans_le a),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hr.le))
  rw [e]
  exact_mod_cast (show (1:ℤ) ≤ |k-m*r| by omega)

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.integral_edge_relation
#print axioms Hollow.Diameter.integral_edge_relation
assert_kernel_only Hollow.Diameter.integral_height
#print axioms Hollow.Diameter.integral_height
assert_kernel_only Hollow.Diameter.marked_height_bound
#print axioms Hollow.Diameter.marked_height_bound
