module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortBasic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

/-!
# Testing partial words without inventing any successful transition

A word followed by its inverse tests its domain and leaves its start
unchanged. Concatenating these tests locks the domains of an entire
family. Only after this test may a permutation completion be used to
infer a genuine return of an original word.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type}

def Return (p : System A I) (xs : List (Word A)) (i : I) :=
  ∀ w ∈ xs, run p w i = some i

def Extends (q : System A I) (w : Word A) (σ : Equiv.Perm I) :=
  ∀ i j, run q w i = some j → σ i = j

def screen (xs : List (Word A)) := xs.flatMap fun w => w ++ undo w

theorem screen_iff (p : System A I) (xs : List (Word A)) (i j : I) :
    run p (screen xs) i = some j ↔ i = j ∧ ∀ w ∈ xs, ∃ y, run p w i = some y := by
  induction xs generalizing i j with
  | nil => simp [screen,run]
  | cons w xs ih =>
    have e : screen (w::xs) = (w ++ undo w) ++ screen xs := rfl
    rw [e,run_append,run_append]
    simp only [Option.bind_eq_some_iff,run_undo,ih,List.forall_mem_cons]
    constructor
    · rintro ⟨z,⟨y,hy,hz⟩,rfl,l⟩
      have eq : z = i := Option.some.inj (((run_undo p w y z).mpr hz).symm.trans
        ((run_undo p w y i).mpr hy))
      subst z
      exact ⟨rfl,⟨y,hy⟩,l⟩
    rintro ⟨rfl,⟨y,hy⟩,l⟩
    exact ⟨i,⟨y,hy,hy⟩,rfl,l⟩

theorem extend_word [Fintype I] (q : System A I) (w : Word A) :
    ∃ σ, Extends q w σ := by
  classical
  let L := {i // ∃ j, run q w i = some j}
  let R := {j // ∃ i, run q w i = some j}
  let l : L → R := fun x => ⟨x.property.choose,x.val,x.property.choose_spec⟩
  let r : R → L := fun y => ⟨y.property.choose,y.val,y.property.choose_spec⟩
  have fw (x : L) : run q w x.val = some (l x).val := x.property.choose_spec
  have bw (y : R) : run q w (r y).val = some y.val := y.property.choose_spec
  have rl (x : L) : r (l x) = x := by
    apply Subtype.ext
    exact Option.some.inj (((run_undo q w _ _).mpr (bw (l x))).symm.trans
      ((run_undo q w _ _).mpr (fw x)))
  have lr (y : R) : l (r y) = y := Subtype.ext (Option.some.inj ((fw (r y)).symm.trans (bw y)))
  let e : L ≃ R := ⟨l,r,rl,lr⟩
  refine ⟨Equiv.extendSubtype e,fun i j h => ?_⟩
  let x : L := ⟨i,j,h⟩
  rw [Equiv.extendSubtype_apply_of_mem e i x.property]
  exact Option.some.inj ((fw x).symm.trans h)

inductive Built (xs : List (Word A)) : Word A → Prop where
  | nil : Built xs []
  | base (w : Word A) (hw : w ∈ xs) : Built xs w
  | append {v w} : Built xs v → Built xs w → Built xs (v++w)
  | reverse {v} : Built xs v → Built xs (undo v)

theorem screen_built (xs : List (Word A)) : Built xs (screen xs) := by
  suffices go : ∀ ys : List (Word A), ys ⊆ xs → Built xs (screen ys) from go xs (by simp)
  intro ys
  induction ys with
  | nil => exact fun _ => .nil
  | cons y ys ih =>
    intro h
    have a := Built.base y (h List.mem_cons_self)
    exact .append (.append a (.reverse a)) (ih fun _ e => h (List.mem_cons_of_mem y e))

theorem Built.preserve {xs : List (Word A)} {v : Word A} (h : Built xs v)
    {p : System A I} {i : I} (r : Return p xs i) : run p v i = some i := by
  induction h with
  | nil => rfl
  | base w hw => exact r w hw
  | append _ _ a b =>
    rw [run_append,a]
    exact b
  | reverse _ a => exact (run_undo ..).mpr a

/-- Only composites and inverses of the specified closed tests enter
the group. The completions themselves may vary on blocked inputs. -/
def completions (q : System A I) (xs : List (Word A)) : Subgroup (Equiv.Perm I) where
  carrier := {σ | ∃ w, Built xs w ∧ Extends q w σ}
  one_mem' := ⟨[],.nil,fun _ _ h => Option.some.inj h⟩
  mul_mem' := by
    rintro a b ⟨v,hv,ve⟩ ⟨w,hw,we⟩
    refine ⟨w++v,.append hw hv,fun i j e => ?_⟩
    rw [run_append,Option.bind_eq_some_iff] at e
    obtain ⟨k,l,r⟩ := e
    rw [Equiv.Perm.mul_apply,we i k l,ve k j r]
  inv_mem' := by
    rintro a ⟨w,h,ext⟩
    refine ⟨undo w,.reverse h,fun i j e => ?_⟩
    exact a.symm_apply_eq.mpr (ext j i ((run_undo ..).mp e)).symm

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
