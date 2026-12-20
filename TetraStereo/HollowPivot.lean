module

public import TetraStereo.HollowDiameterGrid
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Tightening a finite affine majorant

Fix the majorant at an interior base point translated to zero. Pivot in a
direction vanishing on the current contacts, with sign chosen to preserve
or increase the affine integral. A maximal finite contact set spans.
-/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k : ℕ} {S : Set (Space k × ℝ)} {Q : Set (Space k)}

theorem negative_row (hi : (0 : Space k) ∈ interior (convexHull ℝ (Prod.fst '' S)))
    (f : Space k →ₗ[ℝ] ℝ) (fn : f ≠ 0) : ∃ p ∈ S, f p.1 < 0 := by
  by_contra! hn
  have nn : convexHull ℝ (Prod.fst '' S) ⊆ {x | 0 ≤ f x} := by
    apply convexHull_min _ (convex_halfSpace_ge f.isLinear 0)
    rintro _ ⟨p,hp,rfl⟩
    exact hn p hp
  have pos (x : Space k) : 0 ≤ f x := by
    have hm : (0:ℝ) • x ∈ interior (convexHull ℝ (Prod.fst '' S)) := by simpa
    obtain ⟨t,ht,hx⟩ := (continuous_id.smul continuous_const :
      Continuous fun r : ℝ => r • x).tendsto 0 |>.eventually_mem
        (mem_interior_iff_mem_nhds.mp hm) |>.exists_gt
    have hp : 0 ≤ f (t • x) := nn hx
    rw [map_smul,smul_eq_mul] at hp
    exact nonneg_of_mul_nonneg_right hp ht
  apply fn
  apply LinearMap.ext
  intro x
  change f x = 0
  exact le_antisymm (by simpa using pos (-x)) (pos x)

theorem pivot_step (fs : S.Finite) (qe : Q = convexHull ℝ (Prod.fst '' S))
    (hi : (0 : Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (ha : ∀ p ∈ S, p.2 ≤ a p.1)
    (small : Submodule.span ℝ (Prod.fst '' {p ∈ S | a p.1 = p.2}) ≠ ⊤) :
    ∃ b : Space k →ᵃ[ℝ] ℝ, b 0 = a 0 ∧ (∀ p ∈ S, p.2 ≤ b p.1) ∧
      (∫ x in Q, a x) ≤ (∫ x in Q, b x) ∧
      {p ∈ S | a p.1 = p.2} ⊂ {p ∈ S | b p.1 = p.2} := by
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr small)
  have kill (p : Space k × ℝ) (hp : p ∈ S) (he : a p.1 = p.2) : g p.1 = 0 :=
    hk (Submodule.subset_span ⟨p,⟨hp,he⟩,rfl⟩)
  obtain ⟨f,fn,fk,fi⟩ : ∃ f : Space k →ₗ[ℝ] ℝ, f ≠ 0 ∧
      (∀ p ∈ S, a p.1 = p.2 → f p.1 = 0) ∧ 0 ≤ ∫ x in Q, f x := by
    rcases le_total 0 (∫ x in Q, g x) with h|h
    · exact ⟨g,hg,kill,h⟩
    refine ⟨-g,neg_ne_zero.mpr hg,fun p hp he => by simp [kill p hp he],?_⟩
    simp only [LinearMap.neg_apply,integral_neg,neg_nonneg]
    exact h
  let bad := {p ∈ S | f p.1 < 0}
  let ratio := fun p : Space k × ℝ => (a p.1 - p.2) / (-f p.1)
  have bn : bad.Nonempty := by
    obtain ⟨p,hp,hn⟩ := negative_row (qe ▸ hi) f fn
    exact ⟨p,hp,hn⟩
  obtain ⟨p,⟨hp,hn⟩,min⟩ := Set.exists_min_image bad ratio (fs.subset (fun _ h => h.1)) bn
  let t := ratio p
  have tp : 0 < t := div_pos (sub_pos.mpr (lt_of_le_of_ne (ha p hp)
    (fun eq => hn.ne (fk p hp eq.symm)))) (neg_pos.mpr hn)
  let b := a + t • f.toAffineMap
  have ev (x : Space k) : b x = a x + t * f x := rfl
  refine ⟨b,by simp [ev],?_,?_,?_,?_⟩
  · intro q hq
    rw [ev]
    by_cases h : f q.1 < 0
    · have r : t ≤ (a q.1 - q.2) / (-f q.1) := min q ⟨hq,h⟩
      linarith only [(le_div_iff₀ (neg_pos.mpr h)).mp r]
    exact (ha q hq).trans (le_add_of_nonneg_right (mul_nonneg tp.le (not_lt.mp h)))
  · have cp : IsCompact Q := qe.symm ▸ (fs.image Prod.fst).isCompact_convexHull ℝ
    simp_rw [ev]
    have it : IntegrableOn (fun x => t * f x) Q volume :=
      (continuous_const.mul f.continuous_of_finiteDimensional).continuousOn.integrableOn_compact cp
    rw [integral_add (a.continuous_of_finiteDimensional.continuousOn.integrableOn_compact cp)
      it,
      integral_const_mul]
    exact le_add_of_nonneg_right (mul_nonneg tp.le fi)
  · rintro q ⟨hq,he⟩
    exact ⟨hq,by rw [ev,fk q hq he,he,mul_zero,add_zero]⟩
  intro back
  have ep : b p.1 = p.2 := by
    rw [ev]
    have z : t * (-f p.1) = a p.1 - p.2 :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)
    linarith
  exact hn.ne (fk p hp (back ⟨hp,ep⟩).2)

theorem pivot (fs : S.Finite) (qe : Q = convexHull ℝ (Prod.fst '' S))
    (hi : (0 : Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (ha : ∀ p ∈ S, p.2 ≤ a p.1) :
    ∃ b : Space k →ᵃ[ℝ] ℝ, b 0 = a 0 ∧ (∀ p ∈ S, p.2 ≤ b p.1) ∧
      (∫ x in Q, a x) ≤ (∫ x in Q, b x) ∧
      Submodule.span ℝ (Prod.fst '' {p ∈ S | b p.1 = p.2}) = ⊤ := by
  let candidates := {T : Set (Space k × ℝ) | ∃ b : Space k →ᵃ[ℝ] ℝ,
    b 0 = a 0 ∧ (∀ p ∈ S, p.2 ≤ b p.1) ∧ (∫ x in Q, a x) ≤ (∫ x in Q, b x) ∧
      T = {p ∈ S | b p.1 = p.2}}
  have fc : candidates.Finite := fs.powerset.subset (by
    rintro _ ⟨_,_,_,_,rfl⟩
    exact (fun _ h => h.1))
  have nc : candidates.Nonempty := ⟨_,a,rfl,ha,le_rfl,rfl⟩
  obtain ⟨_,⟨b,hb,hc,hd,rfl⟩,mx⟩ := Set.exists_max_image candidates Set.ncard fc nc
  refine ⟨b,hb,hc,hd,?_⟩
  by_contra sm
  obtain ⟨c,ec,sc,ic,big⟩ := pivot_step fs qe hi b hc sm
  exact (Set.ncard_lt_ncard big (fs.subset (fun _ h => h.1))).not_ge
    (mx _ ⟨c,ec.trans hb,sc,hd.trans ic,rfl⟩)

end Hollow.Marked
assert_kernel_only Hollow.Marked.negative_row
#print axioms Hollow.Marked.negative_row
assert_kernel_only Hollow.Marked.pivot_step
#print axioms Hollow.Marked.pivot_step
assert_kernel_only Hollow.Marked.pivot
#print axioms Hollow.Marked.pivot
