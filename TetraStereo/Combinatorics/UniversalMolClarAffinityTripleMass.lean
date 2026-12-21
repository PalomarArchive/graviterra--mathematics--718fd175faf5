module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleCausal

@[expose] public section

/-! # Parseval identity for any number of parallel projective rounds -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

namespace Scheme

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {s : Scheme V m}
  {K : Type*} [Fintype K] (p : K → V → Bool) (a : K → ℂ)

theorem Valid.step (h : s.Valid) (k : ℕ) :
    (∑ z, Complex.normSq (Batch.synthesis (s.trunc (k+1) z) p a z)) =
      ∑ z, Complex.normSq (Batch.synthesis (s.trunc k z) p a z) := by
  let r := s.comparison k (fun _ => false)
  rw [r.partition,r.partition (fun z => Complex.normSq (Batch.synthesis (s.trunc k z) p a z))]
  refine sum_congr rfl fun y _ => ?_
  refine Eq.trans ?_ (((h.comparison k y).synthesis_mass y p a).trans ?_)
  · refine sum_congr rfl fun z e => ?_
    have t : s.cut (k+1) z = y := (r.mem_stage y z).mp e
    have f : s.trunc (k+1) z = s.trunc (k+1) y := by
      rw [←t]
      exact congrArg s.setting (s.cut_twice le_rfl z).symm
    rw [f]
    rfl
  refine sum_congr rfl fun z e => ?_
  have t : s.cut (k+1) z = y := (r.mem_stage y z).mp e
  have f : s.trunc k z = s.trunc k y := by
    rw [←t]
    exact congrArg s.setting (s.cut_twice (Nat.le_succ k) z).symm
  rw [f]
  rfl

theorem Valid.total (h : s.Valid) :
    (∑ z, Complex.normSq (Batch.synthesis (s.setting z) p a z)) =
      ∑ z, Complex.normSq (Batch.synthesis (s.setting fun _ => false) p a z) := by
  have e (k) : (∑ z, Complex.normSq (Batch.synthesis (s.trunc k z) p a z)) =
      ∑ z, Complex.normSq (Batch.synthesis (s.setting fun _ => false) p a z) := by
    induction k with
    | zero => simp only [trunc,cut_bottom]
    | succ k ih => exact (h.step p a k).trans ih
  simpa only [trunc,cut_top] using e m

end Scheme

assert_kernel_only Scheme.Valid.total

end
end TetraStereo.Clar.Affinity.Triple
