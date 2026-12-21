module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenHarmonic

@[expose] public section

/-! # The doubled phase averages to the nonnegative real axis in both classes -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri} {r : Bool} {z : Site → Bool}

def AxisMean (u : ℂ) : Prop := 0 ≤ u.re ∧ u.im = 0

theorem AxisMean.mul {x y : ℂ} (h : AxisMean x) (g : AxisMean y) : AxisMean (x*y) := by
  simp [AxisMean,Complex.mul_re,Complex.mul_im,h.2,g.2,mul_nonneg h.1 g.1]

theorem AxisMean.prod {K : Type*} (S : Finset K) (w : K → ℂ) (h : ∀ i, AxisMean (w i)) :
    AxisMean (∏ i ∈ S, w i) := by
  induction S using Finset.induction with
  | empty => simp [AxisMean]
  | @insert i S e ih =>
    rw [prod_insert e]
    exact (h i).mul ih

theorem Hinge.average (h : Hinge r F) (b : Bool) :
    AxisMean (∑ z, Hidden.second F z * (marker r z b : ℂ)) := by
  have j (z) : (bridge F z).im * marker r z b =
      (if b then (1:ℝ) else 0) * (bridge F z).im := by
    cases u : commonFlag r z
    · simp [h.off u]
    cases b <;> simp [marker,u]
  constructor
  · rw [Complex.re_sum]
    apply sum_nonneg
    intro z _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg (h.second z).1 (by unfold marker; split <;> simp)
  rw [Complex.im_sum]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    fun z => (h.second z).2,mul_assoc,j,←mul_sum,←Complex.im_sum,bridge_total h.palette.frame]
  simp

assert_kernel_only Hinge.average

end
end TetraStereo.Clar.Hidden
