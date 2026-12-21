module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleScheme

@[expose] public section

/-! # Causality fixes all already measured axes on a prefix -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

namespace Scheme

variable {V : Type*} {m : ℕ} {s : Scheme V m}

def early (s : Scheme V m) (k : ℕ) (i : V) := decide ((s.layer i).val < k)
def cut (s : Scheme V m) (k : ℕ) := Batch.report false (s.early k)
def trunc (s : Scheme V m) (k : ℕ) (z : V → Bool) := s.setting (s.cut k z)

theorem cut_twice (s : Scheme V m) {k h : ℕ} (e : k ≤ h) (z) :
    s.cut k (s.cut h z) = s.cut k z := by
  funext i
  by_cases p : (s.layer i).val < k
  · simp [cut,Batch.report,early,p,p.trans_le e]
  simp [cut,Batch.report,early,p]

theorem cut_bottom (s : Scheme V m) (z : V → Bool) : s.cut 0 z = fun _ => false := by
  funext i
  simp [cut,Batch.report,early]

theorem cut_top (s : Scheme V m) (z : V → Bool) : s.cut m z = z := by
  funext i
  simp [cut,Batch.report,early]

theorem Valid.earlier (h : s.Valid) (k : ℕ) (z : V → Bool) (i : V)
    (e : s.early (k+1) i = true) : s.trunc (k+1) z i = s.trunc k z i := by
  have a : (s.layer i).val ≤ k := Nat.le_of_lt_succ (of_decide_eq_true e)
  apply h.causal
  intro j t
  have b := Nat.lt_of_lt_of_le (show (s.layer j).val < (s.layer i).val from t) a
  simp [cut,Batch.report,early,b,b.trans (Nat.lt_succ_self k)]

def comparison (s : Scheme V m) (k : ℕ) (y : V → Bool) : Batch.Plan V Bool :=
  ⟨false,s.early (k+1),s.trunc k y,fun _ => s.trunc (k+1) y⟩

theorem Valid.comparison (h : s.Valid) (k : ℕ) (y : V → Bool) :
    (s.comparison k y).Valid :=
  ⟨h.frame _,fun _ => h.frame _,fun _ => h.earlier k y⟩

end Scheme

assert_kernel_only Scheme.Valid.comparison

end
end TetraStereo.Clar.Affinity.Triple
