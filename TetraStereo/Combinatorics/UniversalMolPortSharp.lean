module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortRecovery

@[expose] public section

/-!
# Total permutations as systems of reversible moves

The return counts of an everywhere-defined action are unchanged under this embedding.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
variable {A I : Type}

def total (f : A → Equiv.Perm I) : System A I where
  step a i := some (Joint.step f a i)
  back := by
    rintro ⟨a,_|_⟩ i j <;> simp [Joint.step,Equiv.symm_apply_eq] <;> exact eq_comm

theorem run_total (f : A → Equiv.Perm I) (w : Word A) (i : I) :
    run (total f) w i = some (Joint.run f w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => exact ih (Joint.step f a i)

theorem trace_total [Fintype I] [DecidableEq I] (f : A → Equiv.Perm I) (ws : List (Word A)) :
    trace (total f) ws = Joint.trace f ws := by
  unfold trace Joint.trace Joint.hits
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,List.all_eq_true,decide_eq_true_eq,run_total,Option.some.injEq]

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
