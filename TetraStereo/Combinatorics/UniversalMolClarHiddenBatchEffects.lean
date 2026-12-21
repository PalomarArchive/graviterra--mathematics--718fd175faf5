module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchOverlap
public import TetraStereo.Combinatorics.UniversalMolClarHiddenCoarse

@[expose] public section

/-! # Two rounds of arbitrary finite local quantum effects -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V Z : Type*} [Fintype Z]

/-- Product effects in each of two rounds. The selection of all later
measurements is a function of the entire first transcript. Unused labels
can be padded by zero effects. -/
structure EffectPlan (V Z : Type*) where
  pad : Z
  early : V → Bool
  initial : V → Z → Obs Bool
  next : (V → Z) → V → Z → Obs Bool

structure EffectPlan.Valid (r : EffectPlan V Z) : Prop where
  base : ∀ i, POVM (r.initial i)
  effects : ∀ y i, POVM (r.next y i)
  keep : ∀ y i, r.early i = true → r.next y i = r.initial i

def EffectPlan.setting (r : EffectPlan V Z) (z : V → Z) :=
  r.next (report r.pad r.early z)

def convertRows (N : Z → Obs Bool) :=
  if e : POVM N then e.refine.choose else 0

theorem convertRows_spec {N : Z → Obs Bool} (e : POVM N) :
    Frame (convertRows N) ∧
      ∀ z x y, N z x y = ∑ t, conj (convertRows N (z,t) x) * convertRows N (z,t) y := by
  rw [convertRows,dite_eq_left e]
  exact e.refine.choose_spec

def EffectPlan.fine (r : EffectPlan V Z) : Plan V (Z × Fin 2) :=
  ⟨(r.pad,0),r.early,fun i => convertRows (r.initial i),
    fun y i => convertRows (r.next (fun j => (y j).1) i)⟩

theorem EffectPlan.Valid.fine {r : EffectPlan V Z} (h : r.Valid) :
    r.fine.Valid := by
  refine ⟨fun i => (convertRows_spec (h.base i)).1,
    fun _ i => (convertRows_spec (h.effects _ i)).1,?_⟩
  exact fun y i a => congrArg convertRows (h.keep (fun j => (y j).1) i a)

theorem EffectPlan.fine_setting (r : EffectPlan V Z) (z : V → Z) (t : V → Fin 2) :
    r.fine.setting (finer (z,t)) = fun i => convertRows (r.setting z i) := by
  have e : (fun j => (r.fine.prefix (finer (z,t)) j).1) = report r.pad r.early z := by
    funext i
    cases a : r.early i <;> simp [Plan.prefix,fine,report,a,finer]
  change (fun i => convertRows (r.next (fun j => (r.fine.prefix (finer (z,t)) j).1) i)) = _
  rw [e]
  rfl

assert_kernel_only EffectPlan.Valid.fine
assert_kernel_only EffectPlan.fine_setting

end
end TetraStereo.Clar.Hidden
