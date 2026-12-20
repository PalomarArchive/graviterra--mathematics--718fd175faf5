module

public import TetraStereo.HollowUnitChord

@[expose] public section

/-! Geometric estimates for the width-two descent. -/
open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Half
open Diameter Chord Hollow.Integral.Clipped

variable {d : ℕ} {K : Set (Space d)} {s w : ℝ}

theorem chart_width (wh : WidthAt K w) (sp : 0 < s) (z : Space d) :
    WidthAt (Diameter.chart K s z) (s*w) := by
  intro f hf
  obtain ⟨a,ha,b,hb,h⟩ := wh f hf
  refine ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,?_⟩
  change s*w ≤ f (z+s • b) - f (z+s • a)
  rw [map_add,map_add,map_smul,map_smul,add_sub_add_left_eq_sub,smul_eq_mul,smul_eq_mul,← mul_sub]
  exact mul_le_mul_of_nonneg_left h sp.le

end Hollow.Half
assert_kernel_only Hollow.Half.chart_width
