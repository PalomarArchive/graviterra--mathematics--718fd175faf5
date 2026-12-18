module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortBasic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Closed paths recover a finite reversible partial system

A word followed by its reverse tests whether it can be traversed at all.
Following one word by the reverse of another compares their endpoints.
These two observations let us match a whole connected component from
a matching pair of rooted return profiles. Equal multiplicities make it
possible to repeat the construction, including for isolated vertices.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {I A : Type} {p q : System A I} {s : Finset (I × I)} {x y : I}

/-- A return test that detects the domain of a partial path. -/
theorem out_and_back (p : System A I) (w : Word A) (x : I) :
    run p (w ++ undo w) x = some x ↔ ∃ y, run p w x = some y := by
  rw [run_append]
  cases e : run p w x with
  | none => simp
  | some y =>
    change run p (undo w) y = some x ↔ ∃ z, some y = some z
    rw [run_undo,e]
    simp

/-- Two traversable paths end together exactly when the mixed trip closes. -/
theorem same_end (p : System A I) {v w : Word A} {i j : I}
    (a : run p v x = some i) (b : run p w x = some j) :
    run p (w ++ undo v) x = some x ↔ i = j := by
  rw [run_append,b]
  change run p (undo v) j = some x ↔ i = j
  rw [run_undo,a,Option.some.injEq]

private inductive Link (s : Finset (I × I)) : Option I → Option I → Prop
  | stop : Link s none none
  | go {i j} : (i,j) ∈ s → Link s (some i) (some j)

private structure Pairing (p q : System A I) (s : Finset (I × I)) : Prop where
  unique : ∀ {a b i j}, (a,b) ∈ s → (i,j) ∈ s → (a = i ↔ b = j)
  stable : ∀ {a b}, (a,b) ∈ s → ∀ w, Link s (run p w a) (run q w b)

private theorem agrees (m : Pairing p q s) (xy : (x,y) ∈ s) (w : Word A) :
    run p w x = some x ↔ run q w y = some y := by
  have helper {i j : Option I} (e : Link s i j) : i = some x ↔ j = some y := by
    cases e with
    | stop => simp
    | go h => rw [Option.some.injEq,Option.some.injEq]; exact m.unique h xy
  exact helper (m.stable xy w)

variable [Fintype I]

private theorem spare (m : Pairing p q s)
    (counts : ∀ P : Word A → Prop,
      Nat.card {i : I // ∀ w, run p w i = some i ↔ P w} =
      Nat.card {j : I // ∀ w, run q w j = some j ↔ P w})
    (hx : ∀ j, (x,j) ∉ s) :
    ∃ y, (∀ w, run p w x = some x ↔ run q w y = some y) ∧ ∀ i, (i,y) ∉ s := by
  classical
  let P := fun w => run p w x = some x
  let X := {i : I // ∀ w, run p w i = some i ↔ P w}
  let Y := {j : I // ∀ w, run q w j = some j ↔ P w}
  by_contra h
  have cover (b : Y) : ∃ i, (i,b.val) ∈ s := by
    by_contra miss
    exact h ⟨b.val,fun w => (b.property w).symm,fun i e => miss ⟨i,e⟩⟩
  let f := fun b => (cover b).choose
  have hf (b : Y) : (f b,b.val) ∈ s := (cover b).choose_spec
  let back : Y → X := fun b => ⟨f b,fun w => (agrees m (hf b) w).trans (b.property w)⟩
  have inj : Function.Injective back := by
    intro a b e
    exact Subtype.ext ((m.unique (hf a) (hf b)).mp (congrArg Subtype.val e))
  have sur := ((Nat.bijective_iff_injective_and_card back).mpr ⟨inj,(counts P).symm⟩).2
  obtain ⟨b,e⟩ := sur ⟨x,fun _ => Iff.rfl⟩
  have eq : f b = x := congrArg Subtype.val e
  exact hx b.val (eq ▸ hf b)

private theorem extend_pairing (m : Pairing p q s) (hx : ∀ j, (x,j) ∉ s)
    (hy : ∀ i, (i,y) ∉ s) (h : ∀ w, run p w x = some x ↔ run q w y = some y) :
    ∃ t, Pairing p q t ∧ s ⊂ t := by
  classical
  let t := Finset.univ.filter fun z : I × I =>
    z ∈ s ∨ ∃ w, run p w x = some z.1 ∧ run q w y = some z.2
  have mem (i j : I) :
      (i,j) ∈ t ↔ (i,j) ∈ s ∨ ∃ w, run p w x = some i ∧ run q w y = some j := by
    simp [t]
  have sub : s ⊆ t := by
    rintro ⟨i,j⟩ ij
    exact (mem i j).mpr (.inl ij)
  have apart {a b i j : I} (old : (a,b) ∈ s) {w : Word A}
      (e : run p w x = some i) (d : run q w y = some j) : a = i ↔ b = j := by
    have l := m.stable old (undo w)
    constructor
    · rintro rfl
      rw [(run_undo p w a x).mpr e] at l
      generalize run q (undo w) b = r at l
      cases l with
      | go k => exact (hx _ k).elim
    rintro rfl
    rw [(run_undo q w b y).mpr d] at l
    generalize run p (undo w) a = r at l
    cases l with
    | go k => exact (hy _ k).elim
  have paths (w : Word A) : Link t (run p w x) (run q w y) := by
    have dom := h (w ++ undo w)
    rw [out_and_back,out_and_back] at dom
    cases e : run p w x <;> cases d : run q w y
    · exact .stop
    · simp [e,d] at dom
    · simp [e,d] at dom
    exact .go ((mem _ _).mpr (.inr ⟨w,e,d⟩))
  refine ⟨t,⟨?_,?_⟩,sub,?_⟩
  · intro a b i j ab ij
    rcases (mem _ _).mp ab with old | ⟨v,pa,qb⟩ <;>
      rcases (mem _ _).mp ij with old' | ⟨w,pi,qj⟩
    · exact m.unique old old'
    · exact apart old pi qj
    · exact (eq_comm.trans (apart old' pa qb)).trans eq_comm
    exact (same_end p pa pi).symm.trans ((h _).trans (same_end q qb qj))
  · intro a b ab w
    rcases (mem _ _).mp ab with old | ⟨v,pa,qb⟩
    · have lift {u v : Option I} (l : Link s u v) : Link t u v := by
        cases l with
        | stop => exact .stop
        | go k => exact .go (sub k)
      exact lift (m.stable old w)
    have l := paths (v ++ w)
    rw [run_append,run_append,pa,qb] at l
    exact l
  intro le
  exact hx y (le ((mem x y).mpr (.inr ⟨[],rfl,rfl⟩)))

theorem conjugate_runs (p q : System A I)
    (counts : ∀ P : Word A → Prop,
      Nat.card {i : I // ∀ w, run p w i = some i ↔ P w} =
      Nat.card {j : I // ∀ w, run q w j = some j ↔ P w}) :
    ∃ u : Equiv.Perm I, ∀ w i, (run p w i).map u = run q w (u i) := by
  classical
  let S := (Finset.univ : Finset (I × I)).powerset.filter (Pairing p q)
  have mem (s) : s ∈ S ↔ Pairing p q s := by simp [S]
  have init : S.Nonempty := ⟨∅,(mem _).mpr ⟨by simp,by simp⟩⟩
  obtain ⟨s,hs,maximal⟩ := S.exists_max_image Finset.card init
  have m := (mem s).mp hs
  have full (x : I) : ∃ y, (x,y) ∈ s := by
    by_contra h
    have hx : ∀ j, (x,j) ∉ s := fun j z => h ⟨j,z⟩
    obtain ⟨y,e,hy⟩ := spare m counts hx
    obtain ⟨t,mt,lt⟩ := extend_pairing m hx hy e
    exact (Finset.card_lt_card lt).not_ge (maximal t ((mem t).mpr mt))
  let f := fun x => (full x).choose
  have hf (x : I) : (x,f x) ∈ s := (full x).choose_spec
  have inj : Function.Injective f := fun a b e => (m.unique (hf a) (hf b)).mpr e
  have agree {a b} (l : Link s a b) : a.map f = b := by
    cases l with
    | stop => rfl
    | go k => exact congrArg some ((m.unique (hf _) k).mp rfl)
  refine ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩, fun w i => ?_⟩
  exact agree (m.stable (hf i) w)

theorem conjugate (p q : System A I)
    (counts : ∀ P : Word A → Prop,
      Nat.card {i : I // ∀ w, run p w i = some i ↔ P w} =
      Nat.card {j : I // ∀ w, run q w j = some j ↔ P w}) :
    ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  obtain ⟨u,h⟩ := conjugate_runs p q counts
  refine ⟨u,fun a i => ?_⟩
  simpa [run] using h [a] i

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
