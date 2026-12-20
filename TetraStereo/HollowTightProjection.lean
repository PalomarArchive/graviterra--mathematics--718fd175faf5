module

public import TetraStereo.HollowContacts
public import TetraStereo.HollowDenominator

@[expose] public section

/-! When multiple lifts have the same projection, an upper support
through the top of the marked fibre still gives a contact hull containing
the marked point. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Roof
open Diameter
variable {d : ℕ} {S : Set (Space d × ℝ)} {f : Space d →ᵃ[ℝ] ℝ}

theorem tight_projection (hf : ∀ x ∈ S, x.2 ≤ f x.1) {p : Space d × ℝ}
    (hp : p ∈ convexHull ℝ S) (eq : p.2 = f p.1) :
    p.1 ∈ convexHull ℝ (Prod.fst '' {x ∈ S | f x.1 = x.2}) := by
  let T : Set (Space d × ℝ) := {z | z.2 ≤ f z.1 ∧ (z.2 = f z.1 →
    z.1 ∈ convexHull ℝ (Prod.fst '' {x ∈ S | f x.1 = x.2}))}
  have sub : S ⊆ T := by
    intro x hx
    exact ⟨hf x hx,fun e => subset_convexHull ℝ _ ⟨x,⟨hx,e.symm⟩,rfl⟩⟩
  have ct : Convex ℝ T := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hs
    change a*x.2+b*y.2 ≤ f (a • x.1+b • y.1) ∧
      (a*x.2+b*y.2 = f (a • x.1+b • y.1) → a • x.1+b • y.1 ∈ _)
    rw [combo f _ _ hs]
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left hx.1 ha.le)
      (mul_le_mul_of_nonneg_left hy.1 hb.le),fun e => ?_⟩
    have ex : x.2 = f x.1 := by
      apply hx.1.eq_of_not_lt
      intro bad
      exact e.not_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left bad ha)
        (mul_le_mul_of_nonneg_left hy.1 hb.le))
    have ey : y.2 = f y.1 := by
      apply hy.1.eq_of_not_lt
      intro bad
      exact e.not_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1 ha.le)
        (mul_lt_mul_of_pos_left bad hb))
    exact convex_convexHull ℝ _ (hx.2 ex) (hy.2 ey) ha.le hb.le hs
  exact (convexHull_min sub ct hp).2 eq


theorem contact_span (hf : ∀ x ∈ S, x.2 ≤ f x.1)
    (hp : (0,f 0) ∈ convexHull ℝ S)
    (sp : Submodule.span ℝ (Prod.fst '' {x ∈ S | f x.1 = x.2}) = ⊤) :
    affineSpan ℝ (Prod.fst '' {x ∈ S | f x.1 = x.2}) = ⊤ := by
  let T := Prod.fst '' {x ∈ S | f x.1 = x.2}
  have z : (0 : Space d) ∈ affineSpan ℝ T :=
    convexHull_subset_affineSpan T (tight_projection hf hp rfl)
  have span : Submodule.span ℝ T ≤ (affineSpan ℝ T).direction := by
    apply Submodule.span_le.mpr
    intro x hx
    have mem := (AffineSubspace.vsub_right_mem_direction_iff_mem z x).mpr (mem_affineSpan ℝ hx)
    simpa using mem
  apply top_unique
  intro x _
  apply (AffineSubspace.vsub_right_mem_direction_iff_mem z x).mp
  apply span
  change _ ∈ Submodule.span ℝ (Prod.fst '' {x ∈ S | f x.1 = x.2})
  rw [sp]
  trivial

end Hollow.Roof
assert_kernel_only Hollow.Roof.tight_projection
assert_kernel_only Hollow.Roof.contact_span
#print axioms Hollow.Roof.contact_span
