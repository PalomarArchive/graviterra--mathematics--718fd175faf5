module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityRim

@[expose] public section

/-! # Signal and variance in the interference-free mixture -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem response (f : ∀ i, Frame (F i)) (b : Bool) :
    avg F b (score F) = rate true b * outerMass F + rate false b * innerMass F / 2 := by
  have u (i j : Site) (t : Bool) (h : i ≠ j) (g : adjacent i j = t) :
      ex (law F b) (radial F i j) = rate t b * moment F i j := by
    rw [←g]
    exact first_radial f h b
  change ex (law F b) (score F) = _
  unfold score
  simp only [rim,interior,ex_add,ex_left,u s₀ s₁ true (by decide) rfl,u s₂ s₃ true (by decide) rfl,
    u s₄ s₅ true (by decide) rfl,u s₁ s₂ true (by decide) rfl,
    u s₃ s₄ true (by decide) rfl,u s₅ s₀ true (by decide) rfl,
    u s₀ s₂ false (by decide) rfl,u s₁ s₃ false (by decide) rfl,
    u s₂ s₄ false (by decide) rfl,u s₃ s₅ false (by decide) rfl,
    u s₄ s₀ false (by decide) rfl,u s₅ s₁ false (by decide) rfl,
    u s₀ s₃ false (by decide) rfl,u s₁ s₄ false (by decide) rfl,
    u s₂ s₅ false (by decide) rfl]
  unfold outerMass innerMass rim interior
  ring

theorem blend_response (f : ∀ i, Frame (F i)) : ex (blend F) (score F) = outerMass F / 2 := by
  rw [blend_score,response f,response f]
  norm_num [rate]
  ring

def tailored (F : Site → Z → Bra) (z : Site → Z) := score F z - outerMass F / 2
def variance (F : Site → Z → Bra) := ex (blend F) (fun z => tailored F z ^ 2)

theorem signal (f : ∀ i, Frame (F i)) :
    avg F false (tailored F) - avg F true (tailored F) =
      4/15*(outerMass F + innerMass F) := by
  have u (b) : avg F b (tailored F) = avg F b (score F) - outerMass F/2 := by
    change ex (law F b) (tailored F) = ex (law F b) (score F) - _
    unfold tailored
    rw [ex_sub,ex_const (law_total f b)]
  rw [u,u,response f,response f]
  norm_num [rate]
  ring

theorem variance_eq (f : ∀ i, Frame (F i)) :
    variance F = ex (blend F) (fun z => score F z ^ 2) - (outerMass F)^2/4 := by
  simp only [variance,tailored,sub_sq,ex_add,ex_sub,ex_right,ex_left,blend_response f,
    ex_const (blend_unit f)]
  ring

assert_kernel_only signal
assert_kernel_only variance_eq

end
end TetraStereo.Clar.Affinity.Cyclic
