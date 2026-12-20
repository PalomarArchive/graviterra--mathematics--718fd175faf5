module

public import TetraStereo.HollowMaximalMark

@[expose] public section

/-! Moving a marked quotient by a lattice translation preserves both
eligibility alternatives. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k : ℕ} {Q : Set (Space k)} {a z : Space k}

theorem Eligible.sub (e : Eligible Q a) (hz : z ∈ Lattice k) :
    Eligible ((fun x => x - z) '' Q) (a - z) := by
  have eq : (fun x => x - z) '' Q = (z + ·) ⁻¹' Q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change z + (y - z) ∈ Q
      rwa [show z + (y - z) = y by abel]
    · intro hx
      exact ⟨z+x,hx,show z+x-z = x by abel⟩
  rw [eq]
  refine ⟨Simplex.lattice_sub e.1 hz,?_,?_⟩
  · apply preimage_interior_subset_interior_preimage (continuous_const.add continuous_id')
    change z + (a - z) ∈ interior Q
    rw [show z + (a - z) = a by abel]
    exact e.2.1
  rcases e.2.2 with sm | m
  · left
    rw [measureReal_def,measure_preimage_add]
    exact sm
  right
  intro h he nn
  let b := h.comp (AffineEquiv.constVAdd ℝ (Space k) (-z)).toAffineMap
  have be : b a = 1 := by
    change h (-z + a) = 1
    rwa [add_comm,← sub_eq_add_neg]
  have bn : ∀ x ∈ Q, 0 ≤ b x := by
    intro x hx
    apply nn (-z + x)
    change z + (-z + x) ∈ Q
    simpa using hx
  have s := m b be bn
  rw [← (measurePreserving_add_left volume z).setIntegral_preimage_emb
    (measurableEmbedding_addLeft z) b Q] at s
  change ((k+1).factorial:ℝ) * (∫ x in (z + ·) ⁻¹' Q, h (-z + (z + x))) <
    (f 1 k:ℝ)^2 at s
  simpa only [neg_add_cancel_left] using s

theorem Eligible.zero (e : Eligible Q a) :
    Eligible ((fun x => x - a) '' Q) 0 := by
  simpa only [sub_self] using e.sub e.1

end Hollow.Marked
assert_kernel_only Hollow.Marked.Eligible.sub
assert_kernel_only Hollow.Marked.Eligible.zero
#print axioms Hollow.Marked.Eligible.zero
