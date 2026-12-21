module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityJoint

@[expose] public section

/-! # The imaginary quadrature from positivity of the common cross real part -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

theorem Straight.norm {x : ℂ} (h : Straight x) : ‖x‖ = |x.re| + |x.im| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rcases h with h|h <;> simp [h,sq]

def Coherent (F : Site → Bool → Bra) : Prop :=
  ∀ z, 0 ≤ (conj (term F false z)*term F true z).re

theorem imaginary_joint (p : Palette F C) (e : hits C false = hits C true) (w : Bright F C)
    (h : Indexed F C) (c : Coherent F) :
    Real.sqrt 240 * (∑ z, |(cross F z).im|) = 2 * (joint (hits C false) - 2) := by
  let K z := conj (term F false z) * term F true z
  have f (z) : Real.sqrt 240 * |(cross F z).im| = 2 * (shared F z - (K z).re) := by
    rw [←abs_of_nonneg (Real.sqrt_nonneg 240),←abs_mul,(parts z).2,abs_mul]
    have d : Straight (K z) := h.cross e z
    have u : shared F z = (K z).re + |(K z).im| := by
      have g := d.norm
      rw [abs_of_nonneg (c z)] at g
      rw [←g]
      simp [K,shared]
    rw [u]
    norm_num [K]
  have k : ∑ z, (K z).re = 2 := by
    rw [←Complex.re_sum]
    simp [K,total_cross p.frame (by decide : false ≠ true)]
  rw [mul_sum]
  simp only [f,←mul_sum,sum_sub_distrib,k,joint_count p e w]

theorem real_straight (r : RealRows F) (z : Site → Bool) :
    (conj (term F false z)*term F true z).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [map_mul,real_term r true z,real_term r,real_term r]

theorem imaginary_zero (r : RealRows F) (z : Site → Bool) : (cross F z).im = 0 := by
  apply Or.resolve_left _ (show Real.sqrt 240 ≠ 0 by positivity)
  apply mul_eq_zero.mp
  rw [(parts z).2,real_straight r,mul_zero]

assert_kernel_only imaginary_joint
assert_kernel_only imaginary_zero

end
end TetraStereo.Clar.Affinity
