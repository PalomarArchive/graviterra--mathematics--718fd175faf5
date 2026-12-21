module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchEffects

@[expose] public section

/-! # Outcome statistics and spectral refinement commute with feedback -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I Z : Type*} [Fintype I] [Fintype Z] {v : Bits I → ℂ}
  {r : Plan (Sites I) Z} {s : EffectPlan (Sites I) Z}

theorem batchTable_dist (h : r.Valid) (u : energy (vector v) = 1) :
    Distribution (batchTable r v) := by
  refine ⟨fun _ => Complex.normSq_nonneg _,?_⟩
  have e (F : Sites I → Z → Bra) (z) :
      synthesis F id v z = observed F v z :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [show batchTable r v = fun z => table (r.setting z) v z from rfl,
    r.reports (fun F z => table F v z), ←(table_dist h.base u).2, r.partition (table r.initial v)]
  exact sum_congr rfl fun y _ => by
    simpa only [e] using! h.synthesis_mass y id v

def batchRecord (s : EffectPlan (Sites I) Z) (v : Bits I → ℂ) (z : Sites I → Z) :=
  record (s.setting z) v z

theorem batchRefined (h : s.Valid) (v : Bits I → ℂ) (z : Sites I → Z) :
    batchRecord s v z = ∑ t, batchTable s.fine v (finer (z,t)) := by
  let F (i) := convertRows (s.setting z i)
  have p (i) : ∀ a x y, s.setting z i a x y = ∑ t, conj (F i (a,t) x) * F i (a,t) y :=
    (convertRows_spec (h.effects _ i)).2
  have e : tens (fun i => s.setting z i (z i)) =
      ∑ t, Product.effect (row F (finer (z,t))) := by
    funext x y
    simp only [tens,p,Fintype.prod_sum,Finset.sum_apply,Product.effect,row,map_prod,←prod_mul_distrib]
    rfl
  simp only [batchRecord,record,e,read_vector,form_sum,Complex.re_sum,Product.form_effect,
    batchTable,s.fine_setting,table,observed_dot,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  rfl

theorem batchRecord_dist (h : s.Valid) (u : energy (vector v) = 1) :
    Distribution (batchRecord s v) :=
  coarse_dist finer (batchRefined h v) (batchTable_dist h.fine u)

theorem Layout.batch_povm {J : Type*} [Fintype J] {n : ℕ} (l : Layout I J n) (h : s.Valid) :
    variation (batchRecord s (l.cat false)) (batchRecord s (l.cat true)) ≤ threshold ^ n :=
  (coarse_le finer (batchRefined h _) (batchRefined h _)).trans (l.batch_frames h.fine)

assert_kernel_only batchTable_dist
assert_kernel_only batchRefined
assert_kernel_only batchRecord_dist
assert_kernel_only Layout.batch_povm

end
end TetraStereo.Clar.Hidden
