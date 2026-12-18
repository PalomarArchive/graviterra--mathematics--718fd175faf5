module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointProfile
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Reversible moves with missing transitions

An attempted move can fail. If it succeeds, reversing its direction
recovers the starting site. A failed path stays failed. Tests count
only complete walks that finish at their own starting site.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

structure System (A I : Type) where
  step : A × Bool → I → Option I
  back : ∀ a i j, step a i = some j ↔ step (a.1,!a.2) j = some i

variable {A I : Type}

abbrev Word (A : Type) := List (A × Bool)

def run (p : System A I) : Word A → I → Option I
  | [],i => some i
  | a::w,i => (p.step a i).bind (run p w)

def undo : Word A → Word A
  | [] => []
  | a::w => undo w ++ [(a.1,!a.2)]

theorem run_append (p : System A I) (v w : Word A) (i : I) :
    run p (v++w) i = (run p v i).bind (run p w) := by
  induction v generalizing i with
  | nil => rfl
  | cons a v ih =>
    simp only [List.cons_append,run]
    cases p.step a i with
    | none => rfl
    | some j => exact ih j

theorem run_undo (p : System A I) (w : Word A) (i j : I) :
    run p (undo w) i = some j ↔ run p w j = some i := by
  induction w generalizing i j with
  | nil => simp [run,undo,eq_comm]
  | cons a w ih =>
    have one (x : I) : run p [(a.1,!a.2)] x = p.step (a.1,!a.2) x := by
      simp [run]
    rw [undo,run_append]
    change _ ↔ (p.step a j).bind (run p w) = some i
    simp only [Option.bind_eq_some_iff,one,ih,← p.back a,and_comm]

def trace [Fintype I] [DecidableEq I] (p : System A I) (ws : List (Word A)) : ℕ :=
  Joint.hits Finset.univ (fun w i => decide (run p w i = some i)) ws

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
