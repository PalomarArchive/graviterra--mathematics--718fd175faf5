module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointResult
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Joint return counts of bounded arity determine a permutation action

Read each word from the left, with a true flag for an inverse gate.
The observed count uses a single starting sheet across the entire list.
The bound controls how many words are tested together. It places no
restriction on word lengths, and the alphabet may be infinite.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint

variable {A I : Type}

def step (f : A → Equiv.Perm I) (a : A × Bool) : Equiv.Perm I :=
  if a.2 then (f a.1).symm else f a.1

def run (f : A → Equiv.Perm I) : List (A × Bool) → Equiv.Perm I
  | [] => Equiv.refl _
  | a :: w => (step f a).trans (run f w)

private theorem run_append (f : A → Equiv.Perm I) (v w : List (A × Bool)) :
    run f (v ++ w) = run f w * run f v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.cons_append,run,ih]; rfl

private def undo : List (A × Bool) → List (A × Bool)
  | [] => []
  | (a,b) :: w => undo w ++ [(a,!b)]

private theorem run_undo (f : A → Equiv.Perm I) (w : List (A × Bool)) :
    run f (undo w) = (run f w)⁻¹ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨a,b⟩ := a
    rw [undo,run_append,ih]
    cases b <;> rfl

/-- Both actions must come from the very same word. -/
private def reachable (f g : A → Equiv.Perm I) : Subgroup (Equiv.Perm I × Equiv.Perm I) where
  carrier := {z | ∃ w, (run f w,run g w) = z}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨w ++ v,by rw [run_append,run_append]; rfl⟩
  inv_mem' := by
    rintro _ ⟨w,rfl⟩
    exact ⟨undo w,by rw [run_undo,run_undo]; rfl⟩

theorem run_conjugate (f g : A → Equiv.Perm I) (u : Equiv.Perm I)
    (h : ∀ a i, u (f a i) = g a (u i)) (w : List (A × Bool)) (i : I) :
    u (run f w i) = run g w (u i) := by
  have letter (a : A × Bool) (j : I) : u (step f a j) = step g a (u j) := by
    rcases a with ⟨a,_|_⟩
    · exact h a j
    change u ((f a).symm j) = (g a).symm (u j)
    apply (g a).injective
    rw [← h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => simp only [run,Equiv.trans_apply,ih,letter]

variable [Fintype I] [DecidableEq I]

def trace (f : A → Equiv.Perm I) (ws : List (List (A × Bool))) : ℕ :=
  hits Finset.univ (fun w i => decide (run f w i = i)) ws

theorem trace_conjugate (f g : A → Equiv.Perm I) (u : Equiv.Perm I)
    (h : ∀ a i, u (f a i) = g a (u i)) (ws : List (List (A × Bool))) :
    trace f ws = trace g ws := by
  apply Finset.card_bijective u u.bijective
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true,decide_eq_true_eq,
    ← run_conjugate f g u h,Equiv.apply_eq_iff_eq]

theorem words (f g : A → Equiv.Perm I) (k : ℕ)
    (small : Fintype.card I < 2^(k+1))
    (h : ∀ ws : List (List (A × Bool)), ws.length ≤ k → trace f ws = trace g ws) :
    ∃ u : Equiv.Perm I, ∀ a i, u (f a i) = g a (u i) := by
  let H := reachable f g
  let p : H →* Equiv.Perm I := (MonoidHom.fst _ _).comp H.subtype
  let q : H →* Equiv.Perm I := (MonoidHom.snd _ _).comp H.subtype
  let read : List (A × Bool) → H := fun w => ⟨(run f w,run g w),w,rfl⟩
  have sur : Function.Surjective read := by
    rintro ⟨z,w,e⟩
    exact ⟨w,Subtype.ext e⟩
  have agree (xs : List H) (short : xs.length ≤ k) :
      hits Finset.univ (fixes p) xs = hits Finset.univ (fixes q) xs := by
    obtain ⟨ws,rfl⟩ := List.map_surjective_iff.mpr sur xs
    rw [List.length_map] at short
    simp only [hits,List.all_map]
    exact h ws short
  obtain ⟨u,e⟩ := complete p q k small agree
  exact ⟨u,fun a i => e (read [(a,false)]) i⟩

theorem words_iff (f g : A → Equiv.Perm I) (k : ℕ) (small : Fintype.card I < 2^(k+1)) :
    (∀ ws : List (List (A × Bool)), ws.length ≤ k → trace f ws = trace g ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, u (f a i) = g a (u i) := by
  refine ⟨words f g k small,?_⟩
  rintro ⟨u,h⟩ ws _
  exact trace_conjugate f g u h ws

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
