module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchEnvelope
public import TetraStereo.Combinatorics.UniversalMolClarHiddenVariation

@[expose] public section

/-! # A dimension-independent two-round visibility exponent -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {r : Plan (Sites I) Z}

theorem Layout.partial_product (pad : Z) (A : Sites I → Bool) (F : Sites I → Z → Bra)
    (y : Sites I → Z) :
    (∑ z ∈ Batch.segment pad A y,
      ‖observed (gauge F) (l.branch false) z‖ * ‖observed (gauge F) (l.branch true) z‖) =
      (∏ k, front pad ((l.groups A).1 k) ((l.groups F).1 k) ((l.groups y).1 k)) *
        (∏ j, rear pad ((l.groups A).2 j) ((l.groups F).2 j) ((l.groups y).2 j)) := by
  let T := fun k z => ‖block ((l.groups F).1 k) false z‖ * ‖block ((l.groups F).1 k) true z‖
  let U := fun j z => ‖residue ((l.groups F).2 j) z‖ * ‖residue ((l.groups F).2 j) z‖
  apply Eq.trans _ (l.segment_total pad A y T U)
  refine sum_congr rfl fun z _ => ?_
  simp only [l.factor,norm_mul,norm_prod,T,U,prod_mul_distrib]
  ring

theorem Layout.batch_overlap (h : r.Valid) :
    (∑ z, ‖observed (gauge (r.setting z)) (l.branch false) z‖ *
      ‖observed (gauge (r.setting z)) (l.branch true) z‖) ≤ threshold ^ n := by
  rw [r.reports (fun F z =>
    ‖observed (gauge F) (l.branch false) z‖ * ‖observed (gauge F) (l.branch true) z‖)]
  simp only [Plan.stage,l.partial_product]
  exact l.envelope_bound h

def switched (r : Plan (Sites I) Z) : Plan (Sites I) Z :=
  ⟨r.pad,r.early,gauge r.initial,fun y => gauge (r.next y)⟩

omit [Fintype I] [Fintype J] in
theorem switched_valid (h : r.Valid) : (switched r).Valid := by
  refine ⟨gauge_frame h.base,fun y => gauge_frame (h.frame y),?_⟩
  rintro y (i|i) a <;> simp only [switched,gauge,Sum.elim_inl,Sum.elim_inr,
    h.keep y _ a]

def batchTable (r : Plan (Sites I) Z) (v : Bits I → ℂ) (z : Sites I → Z) := table (r.setting z) v z

theorem Layout.batch_frames (h : r.Valid) :
    variation (batchTable r (l.cat false)) (batchTable r (l.cat true)) ≤ threshold ^ n := by
  apply le_trans _ (l.batch_overlap (switched_valid h))
  refine sum_le_sum fun z _ => ?_
  rw [show (switched r).setting z = gauge (r.setting z) from rfl,gauge_gauge]
  exact l.bound z

assert_kernel_only Layout.batch_overlap
assert_kernel_only Layout.batch_frames

end
end TetraStereo.Clar.Hidden
