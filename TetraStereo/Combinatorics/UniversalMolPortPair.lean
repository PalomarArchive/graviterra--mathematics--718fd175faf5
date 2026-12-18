module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortGuard
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

/-!
# A common finite group for two partial systems

The same word must witness both extensions. A finite out-and-back test
isolates precisely the starts on which all generated words succeed.
We can then average over the paired group without altering a single
return on those starts.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type}

def paired (p q : System A I) (xs : List (Word A)) :
    Subgroup (Equiv.Perm I × Equiv.Perm I) where
  carrier := {z | ∃ w, Built xs w ∧ Extends p w z.1 ∧ Extends q w z.2}
  one_mem' := ⟨[],.nil,fun _ _ h => Option.some.inj h,fun _ _ h => Option.some.inj h⟩
  mul_mem' := by
    rintro a b ⟨v,hv,vp,vq⟩ ⟨w,hw,wp,wq⟩
    refine ⟨w++v,.append hw hv,?_,?_⟩
    · intro i j e
      rw [run_append,Option.bind_eq_some_iff] at e
      obtain ⟨z,l,r⟩ := e
      exact (congrArg a.1 (wp i z l)).trans (vp z j r)
    · intro i j e
      rw [run_append,Option.bind_eq_some_iff] at e
      obtain ⟨z,l,r⟩ := e
      exact (congrArg a.2 (wq i z l)).trans (vq z j r)
  inv_mem' := by
    rintro a ⟨w,h,ep,eq⟩
    exact ⟨undo w,.reverse h,
      fun _ _ e => a.1.symm_apply_eq.mpr (ep _ _ ((run_undo ..).mp e)).symm,
      fun _ _ e => a.2.symm_apply_eq.mpr (eq _ _ ((run_undo ..).mp e)).symm⟩

def Alive (xs : List (Word A)) (p : System A I) (i : I) :=
  ∀ w, Built xs w → ∃ j, run p w i = some j

variable [Fintype I]

private theorem finite_blockers (xs : List (Word A)) (p : System A I) :
    ∃ vs : List (Word A), (∀ w ∈ vs, Built xs w) ∧
      ∀ i, (∀ w ∈ vs, ∃ j, run p w i = some j) → Alive xs p i := by
  classical
  have get (i : I) : ∃ w, Built xs w ∧ ((∃ j, run p w i = some j) → Alive xs p i) := by
    by_cases a : Alive xs p i
    · exact ⟨[],.nil,fun _ => a⟩
    unfold Alive at a
    obtain ⟨w,h⟩ := not_forall.mp a
    obtain ⟨b,n⟩ := Classical.not_imp.mp h
    exact ⟨w,b,fun e => (n e).elim⟩
  choose f b h using get
  refine ⟨Finset.univ.toList.map f,fun w hw => ?_,fun i l => h i (l _ ?_)⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact b i
  · exact List.mem_map_of_mem (by simp)

theorem domain_word (xs : List (Word A)) (p q : System A I) :
    ∃ d : Word A, (∀ i j, run p d i = some j ↔ i = j ∧ Alive xs p i) ∧
      (∀ i j, run q d i = some j ↔ i = j ∧ Alive xs q i) := by
  obtain ⟨u,b,h⟩ := finite_blockers xs p
  obtain ⟨v,c,g⟩ := finite_blockers xs q
  have ok : ∀ w ∈ u ++ v, Built xs w := List.forall_mem_append.mpr ⟨b,c⟩
  refine ⟨screen (u++v),fun i j => ?_,fun i j => ?_⟩
  · rw [screen_iff]
    exact and_congr_right' ⟨fun a => h i fun w m => a _ (List.mem_append_left v m),
      fun a w m => a _ (ok w m)⟩
  · rw [screen_iff]
    exact and_congr_right' ⟨fun a => g i fun w m => a _ (List.mem_append_right u m),
      fun a w m => a _ (ok w m)⟩

open scoped Classical in
noncomputable def living (xs : List (Word A)) (p : System A I) :=
  Finset.univ.filter (Alive xs p)

theorem living_mem (xs : List (Word A)) (p : System A I) (i : I) :
    i ∈ living xs p ↔ Alive xs p i := by simp [living]

def encodeTests {G : Type} (d : Word A) (f : G → Word A) : List G → List (Word A)
  | [] => [d]
  | g::gs => (d ++ f g) :: gs.map f

theorem encode_length {G : Type} (d : Word A) (f : G → Word A)
    (k : ℕ) (pos : 0 < k) (gs : List G) (h : gs.length ≤ k) :
    (encodeTests d f gs).length ≤ k := by
  cases gs with
  | nil => exact pos
  | cons _ _ => simpa [encodeTests] using h

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
