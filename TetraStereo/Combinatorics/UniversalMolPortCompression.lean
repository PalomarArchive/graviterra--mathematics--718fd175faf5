module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortGuard
public import TetraStereo.Combinatorics.UniversalMolMirrorJointSelection

@[expose] public section

/-!
# A logarithmic number of simultaneous returns suffices, even with failures

Pick permutation extensions of composites in one system. Prefix each
selected composite by a domain test before transferring its count.
In any other system a common return of the original words still passes
every new test. This one-sided implication is essential.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} [Fintype I] [DecidableEq I]

private theorem nonempty_selection (H : Subgroup (Equiv.Perm I)) (k : ℕ)
    (pos : 0 < k) (small : Fintype.card I < 2^(k+1)) :
    ∃ ts : List H, ts ≠ [] ∧ ts.length ≤ k ∧
      ∀ i, (∀ t ∈ ts, t.val i = i) → ∀ t : H, t.val i = i := by
  classical
  obtain ⟨ts,n,h⟩ := Joint.select H.subtype k small
  cases ts with
  | nil => exact ⟨[1],by simp,pos,fun i _ => h i (by simp)⟩
  | cons a ts => exact ⟨a::ts,by simp,n,h⟩

theorem compress (q : System A I) (xs : List (Word A)) (k : ℕ)
    (pos : 0 < k) (small : Fintype.card I < 2^(k+1)) :
    ∃ ys : List (Word A), ys.length ≤ k ∧ (∀ w ∈ ys, Built xs w) ∧
      ∀ i, Return q ys i ↔ Return q xs i := by
  classical
  let H := completions q xs
  obtain ⟨ts,ne,n,fix⟩ := nonempty_selection H k pos small
  have get (t : H) : ∃ w, Built xs w ∧ Extends q w t.val := t.property
  choose f b h using get
  let ys := ts.map fun t => screen xs ++ f t
  have built : ∀ w ∈ ys, Built xs w := by
    intro w hw
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hw
    exact .append (screen_built xs) (b t)
  refine ⟨ys,by simpa [ys] using n,built,fun i => ⟨fun r w hw => ?_,
    fun r v hv => (built v hv).preserve r⟩⟩
  have pass (t : H) (ht : t ∈ ts) :
      (∀ u ∈ xs, ∃ j, run q u i = some j) ∧ t.val i = i := by
    have e := r (screen xs ++ f t) (List.mem_map_of_mem ht)
    rw [run_append, Option.bind_eq_some_iff] at e
    obtain ⟨z,left,right⟩ := e
    obtain ⟨rfl,ok⟩ := (screen_iff ..).mp left
    exact ⟨ok,h t _ _ right⟩
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil ts ne
  obtain ⟨y,e⟩ := (pass t ht).1 w hw
  obtain ⟨σ,ext⟩ := extend_word q w
  have e' : σ i = i := fix i (fun u hu => (pass u hu).2) ⟨σ,w,.base w hw,ext⟩
  exact (show y = i from (ext i y e).symm.trans e') ▸ e

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
