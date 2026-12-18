module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortPair

@[expose] public section

/-!
# From simultaneous return tests to joint fixed-point counts

Each system is restricted to the starts that survive a shared screen.
All group elements then have word representatives that agree with their
action on every surviving start. The empty list tests the screen alone.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I G : Type} [Fintype I] [DecidableEq I] [Group G]

theorem encode_hits (p : System A I) (xs : List (Word A))
    (d : Word A) (hd : ∀ i j, run p d i = some j ↔ i = j ∧ Alive xs p i)
    (a : G →* Equiv.Perm I) (f : G → Word A)
    (b : ∀ g, Built xs (f g)) (e : ∀ g, Extends p (f g) (a g)) (gs : List G) :
    trace p (encodeTests d f gs) = Joint.hits (living xs p) (Joint.fixes a) gs := by
  unfold trace Joint.hits
  congr 1
  ext i
  have yes (live : Alive xs p i) (g : G) : run p (f g) i = some i ↔ a g i = i := by
    obtain ⟨j,h⟩ := live _ (b g)
    rw [h,e g _ _ h,Option.some.injEq]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,living_mem]
  cases gs with
  | nil => simp [encodeTests,hd]
  | cons g gs =>
    simp only [List.all_eq_true,decide_eq_true_eq,
      encodeTests,List.forall_mem_cons,List.forall_mem_map,Joint.fixes,
      run_append,Option.bind_eq_some_iff,hd]
    constructor
    · rintro ⟨⟨j,⟨rfl,l⟩,u⟩,v⟩
      exact ⟨l,(yes l g).mp u,fun z m => (yes l z).mp (v z m)⟩
    · rintro ⟨l,u,v⟩
      exact ⟨⟨i,⟨rfl,l⟩,(yes l g).mpr u⟩,fun z m => (yes l z).mpr (v z m)⟩

open scoped Classical in
noncomputable def fixedCount (a : G →* Equiv.Perm I) (s : Finset I) :=
  (s.filter (fun i => ∀ g, a g i = i)).card

theorem trace_fixed (p : System A I) (xs : List (Word A))
    (a : G →* Equiv.Perm I) (rep : ∀ g, ∃ w, Built xs w ∧ Extends p w (a g))
    (lift : ∀ w ∈ xs, ∃ g, Extends p w (a g)) :
    trace p xs = fixedCount a (living xs p) := by
  classical
  unfold trace Joint.hits fixedCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true,decide_eq_true_eq,
    living_mem]
  constructor
  · intro r
    refine ⟨fun _ h => ⟨i,h.preserve r⟩,fun g => ?_⟩
    obtain ⟨w,b,e⟩ := rep g
    exact e i i (b.preserve r)
  · rintro ⟨live,h⟩ w hw
    obtain ⟨g,e⟩ := lift w hw
    obtain ⟨j,e'⟩ := live w (.base w hw)
    rw [e',← e i j e',h]

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
