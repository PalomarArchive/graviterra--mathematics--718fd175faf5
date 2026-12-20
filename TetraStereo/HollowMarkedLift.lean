module

public import TetraStereo.HollowMarkedSection
public import TetraStereo.HollowHighCheckLift

@[expose] public section

/-! A marked first-moment bound controls every lifted volume.
The argument takes place in split real coordinates and needs no section
vertex representation. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k j : ℕ} {K : Set (Space k × Space (j+1))} {a : Space k} {G W : ℝ}

/-- First moments of affine nonnegative functions of value one at a. -/
def First (Q : Set (Space k)) (a : Space k) (G : ℝ) : Prop :=
  ∀ h : Space k →ᵃ[ℝ] ℝ, h a = 1 → (∀ y ∈ Q, 0 ≤ h y) →
    ((k+1).factorial:ℝ) * (∫ y in Q, h y) ≤ G^2

theorem first_positive {Q : Set (Space k)} (hk : IsCompact Q) (ha : a ∈ interior Q)
    {h : Space k →ᵃ[ℝ] ℝ} (eq : h a = 1) (nn : ∀ y ∈ Q, 0 ≤ h y) :
    0 < ((k+1).factorial:ℝ) * (∫ y in Q, h y) := by
  have ct := h.continuous_of_finiteDimensional
  have p : 0 < h a := by rw [eq]; norm_num
  refine mul_pos (by positivity) ?_
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hk.measurableSet).mono (fun y hy => nn y hy))
    (ct.continuousOn.integrableOn_compact hk)).mpr
  have op : IsOpen ({y | 0 < h y} ∩ interior Q) :=
    (isOpen_lt continuous_const ct).inter isOpen_interior
  refine (op.measure_pos volume ⟨a,p,ha⟩).trans_le (measure_mono ?_)
  exact fun y hy => ⟨(show 0 < h y from hy.1).ne',interior_subset hy.2⟩

theorem lift (hk : IsCompact K) (cv : Convex ℝ K) (kp : 0 < k)
    (ha : a ∈ interior (base K)) (ma : 0 < mass K a)
    (wp : 0 < W) (we : W = (k.factorial : ℝ) * volume.real (base K))
    (gp : 0 ≤ G) (universal : First (base K) a W) (mark : First (base K) a G) :
    ((k+j+1).factorial:ℝ) * volume.real K * (max G W)^j ≤
      ((j+1).factorial:ℝ) * mass K a * (G^2)^(j+1) := by
  obtain ⟨h,e,nn,le⟩ := normal cv hk (Nat.succ_pos _) ha ma
  have bc : IsCompact (base K) := hk.image continuous_fst
  have cc : Convex ℝ (base K) := cv.linear_image (LinearMap.fst ℝ (Space k) _)
  have pv : 0 < volume.real (base K) :=
    pos_of_mul_pos_right (show 0 < (k.factorial : ℝ)*volume.real (base K) by rwa [← we])
      (by positivity)
  have ip := first_positive bc ha e nn
  have cmp := Facet.concrete_moment kp bc cc pv nn
    ⟨a,interior_subset ha,by rw [e]; norm_num⟩ we rfl ip j
  have coeff := HighCheck.coefficient wp.le gp ip.le (universal h e nn) (mark h e nn) j
  have dp : 0 ≤ max G W := le_trans gp (le_max_left _ _)
  have fp : 0 < ((j+1).factorial:ℝ) := by positivity
  have cp : 0 ≤ ((k+j+1).factorial:ℝ) := by positivity
  rw [div_mul_eq_mul_div,← mul_div_assoc] at cmp
  have cmp' := (div_le_iff₀ fp).mp cmp
  apply (mul_le_mul_iff_right₀ (pow_pos wp j)).mp
  linarith only [
    mul_le_mul_of_nonneg_left le
      (mul_nonneg (mul_nonneg cp (pow_nonneg dp j)) (pow_nonneg wp.le j)),
    mul_le_mul_of_nonneg_left cmp' (mul_nonneg ma.le (pow_nonneg dp j)),
    mul_le_mul_of_nonneg_left coeff (mul_nonneg ma.le fp.le)]

end Hollow.Marked
assert_kernel_only Hollow.Marked.first_positive
assert_kernel_only Hollow.Marked.lift
#print axioms Hollow.Marked.lift
