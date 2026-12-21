module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchRecord
public import TetraStereo.Combinatorics.UniversalMolClarHiddenRisk

@[expose] public section

/-! # Fully adaptive tests with two parallel rounds on every copy -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- One fresh copy per measurement node. A node may choose its entire
first batch and all conditional second batches from earlier copies'
outcomes. The two hypotheses always use the same policy. Finite
randomization and early stopping are allowed. -/
inductive TwoTest (v w : Bits I → ℂ) : ℕ → Result → Result → Prop
  | stop (k : ℕ) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      TwoTest v w k ⟨p,0⟩ ⟨p,0⟩
  | random {k : ℕ} {K : Type} [Fintype K] (P : K → ℝ) (p : Distribution P)
      {A B : K → Result} (next : ∀ z, TwoTest v w k (A z) (B z)) :
      TwoTest v w k (mix P A 0) (mix P B 0)
  | rows {k : ℕ} {Z : Type} [Fintype Z] (s : Plan (Sites I) Z) (h : s.Valid)
      {A B : (Sites I → Z) → Result} (next : ∀ z, TwoTest v w k (A z) (B z)) :
      TwoTest v w (k+1) (mix (batchTable s v) A 1) (mix (batchTable s w) B 1)
  | effects {k : ℕ} {Z : Type} [Fintype Z] (s : EffectPlan (Sites I) Z) (h : s.Valid)
      {A B : (Sites I → Z) → Result} (next : ∀ z, TwoTest v w k (A z) (B z)) :
      TwoTest v w (k+1) (mix (batchRecord s v) A 1) (mix (batchRecord s w) B 1)

theorem TwoTest.complement (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1) (t : TwoTest v w k x y) :
    TwoTest v w k x.flip y.flip := by
  induction t with
  | stop k p lo hi => exact .stop k (1-p) (sub_nonneg.mpr hi) (sub_le_self _ lo)
  | random P p _ ih =>
    rw [flip_mix p,flip_mix p]
    exact .random P p ih
  | rows s h _ ih =>
    rw [flip_mix (batchTable_dist h hv),flip_mix (batchTable_dist h hw)]
    exact .rows s h ih
  | effects s h _ ih =>
    rw [flip_mix (batchRecord_dist h hv),flip_mix (batchRecord_dist h hw)]
    exact .effects s h ih

theorem Layout.two_protocol {J : Type*} [Fintype J] (l : Layout I J n) (pos : 0 < n)
    (t : TwoTest (l.cat false) (l.cat true) k x y) : Budget (threshold ^ n) k x y := by
  have d := pow_nonneg threshold_pos.le n
  have e := pow_le_one₀ threshold_pos.le threshold_lt.le (n := n)
  induction t with
  | stop k p lo hi =>
    have ok : Proper k ⟨p,0⟩ := ⟨lo,hi,le_rfl,Nat.cast_nonneg _⟩
    refine ⟨ok,ok,?_,?_,?_⟩
    · simpa using pow_le_one₀ (sub_nonneg.mpr e) (sub_le_self 1 d) (n := k)
    · simp
    simp
  | random P p _ ih => exact random_step p d e ih
  | rows _ h _ ih =>
    exact observe_step (batchTable_dist h (l.energy pos false))
      (batchTable_dist h (l.energy pos true)) d e (l.batch_frames h) ih
  | effects _ h _ ih =>
    exact observe_step (batchRecord_dist h (l.energy pos false))
      (batchRecord_dist h (l.energy pos true)) d e (l.batch_povm h) ih

assert_kernel_only TwoTest.complement
assert_kernel_only Layout.two_protocol

end
end TetraStereo.Clar.Hidden
