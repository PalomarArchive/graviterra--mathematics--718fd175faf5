module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortOrbit
public import TetraStereo.Combinatorics.UniversalMolPortFinite
public import TetraStereo.Combinatorics.UniversalMolPortCompression

@[expose] public section

/-!
# Recovering reversible partial systems from bounded observations

Test at most k shared-start returns at once when k is positive and
the population is less than 2^(k+1). Every test word can have fewer
than twice the squared population letters.

The arity must be positive even for one state: an empty list cannot
tell whether a move is enabled.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} (p q : System A I)

theorem run_conjugate (u : Equiv.Perm I)
    (h : ∀ a i, (p.step a i).map u = q.step a (u i)) (w : Word A) (i : I) :
    (run p w i).map u = run q w (u i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [run,run,← h]
    cases p.step a i with
    | none => rfl
    | some j => exact ih j

variable [Fintype I] [DecidableEq I]

theorem trace_conjugate (u : Equiv.Perm I)
    (h : ∀ a i, (p.step a i).map u = q.step a (u i)) (ws : List (Word A)) :
    trace p ws = trace q ws := by
  have eq (w : Word A) (i : I) : run q w (u i) = some (u i) ↔ run p w i = some i := by
    rw [← run_conjugate p q u h]
    cases run p w i <;> simp
  apply Finset.card_bijective u u.bijective
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true,decide_eq_true_eq,eq]

theorem recover (h : ∀ ws, trace p ws = trace q ws) :
    ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  apply conjugate
  intro P
  simpa only [decide_eq_true_eq] using
    Joint.profile_counts (fun w i => decide (run p w i = some i))
      (fun w j => decide (run q w j = some j)) h P

private theorem trace_le (xs ys : List (Word A)) (sub : ∀ i, Return p xs i → Return p ys i) :
    trace p xs ≤ trace p ys := by
  apply Finset.card_le_card
  intro i h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true,decide_eq_true_eq] at h ⊢
  exact sub i h

/-- A compression chosen for the right system only needs to preserve
the original returns on the left. Its extra returners give an inequality. -/
private theorem transfer_le (k : ℕ) (pos : 0 < k) (small : Fintype.card I < 2^(k+1))
    (h : ∀ ws : List (Word A), ws.length ≤ k → trace p ws = trace q ws)
    (xs : List (Word A)) : trace p xs ≤ trace q xs := by
  obtain ⟨ys,len,built,same⟩ := compress q xs k pos small
  exact (trace_le p xs ys (fun _ r w hw => (built w hw).preserve r)).trans
    ((h ys len).le.trans (trace_le q ys xs (fun i => (same i).mp)))

theorem logarithmic_iff (k : ℕ) (pos : 0 < k) (small : Fintype.card I < 2^(k+1)) :
    (∀ ws, Joint.Short (Fintype.card I) k ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  constructor
  · intro h
    have h' := shorten p q k h
    exact recover p q fun xs => le_antisymm (transfer_le p q k pos small h' xs)
      (transfer_le q p k pos small (fun ws n => (h' ws n).symm) xs)
  rintro ⟨u,h⟩ ws _
  exact trace_conjugate p q u h ws

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
