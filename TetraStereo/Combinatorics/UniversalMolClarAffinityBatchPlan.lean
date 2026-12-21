module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchMinimum

@[expose] public section

/-! # Operational model for a parallel batch and a feedback-controlled second batch -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

/-- True sites are measured before feedback. Unreported sites have a fixed
placeholder in the first transcript. The next frame is evaluated once at
that transcript and contains both batches of local rows. -/
structure Plan (I Z : Type*) where
  pad : Z
  early : I → Bool
  initial : I → Z → Bra
  next : (I → Z) → I → Z → Bra

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] {r : Plan I Z}

structure Plan.Valid (r : Plan I Z) : Prop where
  base : ∀ i, Frame (r.initial i)
  frame : ∀ y i, Frame (r.next y i)
  keep : ∀ y i, r.early i = true → r.next y i = r.initial i

def report (pad : Z) (A : I → Bool) (z : I → Z) (i : I) := if A i then z i else pad
def Plan.prefix (r : Plan I Z) := report r.pad r.early
def Plan.setting (r : Plan I Z) (z : I → Z) := r.next (r.prefix z)

def segment (pad : Z) (A : I → Bool) (y : I → Z) := univ.filter fun z => report pad A z = y
def Plan.stage (r : Plan I Z) := segment r.pad r.early

theorem Plan.mem_stage (r : Plan I Z) (y z) : z ∈ r.stage y ↔ r.prefix z = y := by
  simp [stage,segment,Plan.prefix]

theorem Plan.setting_on {y z : I → Z} (e : z ∈ r.stage y) :
    r.setting z = r.next y := by rw [setting,(r.mem_stage _ _).mp e]

theorem Plan.partition {M : Type*} [AddCommMonoid M] (r : Plan I Z) (f : (I → Z) → M) :
    (∑ z, f z) = ∑ y, ∑ z ∈ r.stage y, f z := by
  simp only [stage,segment,sum_filter]
  rw [sum_comm]
  simp

theorem Plan.reports {M : Type*} [AddCommMonoid M]
    (r : Plan I Z) (f : (I → Z → Bra) → (I → Z) → M) :
    (∑ z, f (r.setting z) z) = ∑ y, ∑ z ∈ r.stage y, f (r.next y) z := by
  rw [r.partition]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ e => by rw [setting_on e]

assert_kernel_only Plan.reports

end
end TetraStereo.Clar.Affinity.Batch
