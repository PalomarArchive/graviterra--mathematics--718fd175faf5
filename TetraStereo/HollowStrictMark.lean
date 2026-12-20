module

public import TetraStereo.HollowGapWidth
public import TetraStereo.HollowMaximalMark

@[expose] public section

/-! Strict transfer at a single interior integer. The shorter side exceeds
1/G whenever the full length exceeds 1+1/G and the longer side is at most
one. This strict gap removes the need to classify equality in the area lift. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.HighCheck
variable {G D p q A z : ℝ}

theorem short_mark (gp : 0 < G) {v : ℝ} (short : v ≤ 1+1/G)
    (lift : A ≤ v*G^2) : A ≤ G*(G+1) := by
  refine (lift.trans (mul_le_mul_of_nonneg_right short (sq_nonneg G))).trans_eq ?_
  field_simp

/-- Evaluate the twice-area integral without translating the ambient body. -/
theorem interval_area (h : ℝ →ᵃ[ℝ] ℝ) (hz : h z = 1) (ord : z-p ≤ z+q) :
    2*(∫ t in Icc (z-p) (z+q), h t) =
      2*(p+q)+h.linear 1*(q^2-p^2) := by
  let c := h.linear 1
  have line (x : ℝ) : h x = (1-c*z)+c*x := by
    have t : h.linear (x-z) = h x - h z := h.linear_apply_vsub x z
    have e : h.linear (x-z) = (x-z)*c := by
      simpa only [smul_eq_mul,mul_one,c] using h.linear.map_smul (x-z) (1:ℝ)
    linarith only [e,t,hz]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ord]
  simp_rw [line]
  have ca : IntervalIntegrable (fun _ : ℝ => 1-c*z) volume (z-p) (z+q) :=
    continuous_const.intervalIntegrable _ _
  have cb : IntervalIntegrable (fun x : ℝ => c*x) volume (z-p) (z+q) :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  rw [intervalIntegral.integral_add ca cb,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  unfold c
  ring

/-- The transfer in terms of the actual affine heights over the interval. -/
theorem strict_interval (gp : 0 < G) (gd : G ≤ D)
    (lo : 1/G < p) (pq : p ≤ q) (up : q ≤ 1)
    (h : ℝ →ᵃ[ℝ] ℝ) (hz : h z = 1) (left : 0 ≤ h (z-p))
    (lift : A*D ≤ 2*(∫ t in Icc (z-p) (z+q), h t)*(G^2)^2) :
    A < (G*(G+1))^2 := by
  have pp := (one_div_pos.mpr gp).trans lo
  rw [interval_area h hz (by linarith)] at lift
  refine Marked.strict_new_mark gp gd lo pq up ?_ lift
  have diff : h.linear (z-p-z) = h (z-p) - h z := h.linear_apply_vsub (z-p) z
  have eq : h.linear (z-p-z) = (z-p-z)*h.linear 1 := by
    simpa only [smul_eq_mul,mul_one] using h.linear.map_smul (z-p-z) (1:ℝ)
  linarith only [diff,eq,left,hz]

theorem strict_slice {k : ℕ} {a : Diameter.Space k}
    (gp : 0 < G) (gd : G ≤ D) (lo : 1/G < p) (pq : p ≤ q) (up : q ≤ 1)
    (h : (Diameter.Space k × ℝ) →ᵃ[ℝ] ℝ) (hz : h (a,z) = 1)
    (left : 0 ≤ h (a,z-p))
    (lift : A*D ≤ 2*(∫ t in Icc (z-p) (z+q), h (a,t))*(G^2)^2) :
    A < (G*(G+1))^2 := by
  let g := h.comp ((AffineMap.const ℝ ℝ a).prod (AffineMap.id ℝ ℝ))
  exact strict_interval gp gd lo pq up g (z := z) hz left lift

end Hollow.HighCheck
assert_kernel_only Hollow.HighCheck.short_mark
assert_kernel_only Hollow.HighCheck.interval_area
assert_kernel_only Hollow.HighCheck.strict_interval
assert_kernel_only Hollow.HighCheck.strict_slice
#print axioms Hollow.HighCheck.strict_slice

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {Q : Set (Space (k+1))} {a : Space k} {z : ℤ} {D p q : ℝ}

/-- The auxiliary integral inequality suffices to certify eligibility
of the new interior mark in the standard joined coordinates. -/
theorem eligible_of_interval (lat : a ∈ Lattice k)
    (hi : Diameter.join k (a,z) ∈ interior Q)
    (left : Diameter.join k (a,(z:ℝ)-p) ∈ Q)
    (gp : (0:ℝ) < f 1 k) (gd : (f 1 k:ℝ) ≤ D)
    (lo : 1/(f 1 k:ℝ) < p) (pq : p ≤ q) (up : q ≤ 1)
    (lift : ∀ h : Space (k+1) →ᵃ[ℝ] ℝ, h (Diameter.join k (a,z)) = 1 →
      (∀ y ∈ Q, 0 ≤ h y) →
      ((k+2).factorial:ℝ) * (∫ y in Q, h y) * D ≤
        2*(∫ t in Icc ((z:ℝ)-p) ((z:ℝ)+q), h (Diameter.join k (a,t)))*((f 1 k:ℝ)^2)^2) :
    Eligible Q (Diameter.join k (a,z)) := by
  refine ⟨(join_grid _).mpr ⟨lat,z,rfl⟩,hi,Or.inr ?_⟩
  intro h hz nn
  let g := h.comp (Diameter.join k).toLinearMap.toAffineMap
  have found := HighCheck.strict_slice (a := a) (z := z) gp gd lo pq up g hz
    (nn _ left) (lift h hz nn)
  rw [f.eq_2,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact found

end Hollow.Marked
assert_kernel_only Hollow.Marked.eligible_of_interval
#print axioms Hollow.Marked.eligible_of_interval
