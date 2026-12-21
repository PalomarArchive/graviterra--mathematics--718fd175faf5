module

public import TetraStereo.Combinatorics.UniversalMolClarSignals

@[expose] public section

/-! # An exhaustive search with a finite bit set of used partners

Partial functions use the identity off the current set of
right sites. The search tries every unused neighbor exactly once.
Its recursion is structural on the list of remaining sites.
-/
namespace TetraStereo.Clar.Search
open Finset Matching Equiv
variable {n : ℕ} {g : Patch (Fin n)} {L : List (Fin n)} {u : ℕ}
  {f : Fin n → Fin n} {i j : Fin n}

def mark (u : ℕ) (j : Fin n) := u ||| 2 ^ j.val

@[simp] theorem mark_iff : (mark u i).testBit j.val = false ↔
    u.testBit j.val = false ∧ i ≠ j := by
  simp [mark,Nat.testBit_or,Nat.testBit_two_pow,Fin.val_inj]

def run (g : Patch (Fin n)) : List (Fin n) → ℕ → List (Fin n → Fin n)
  | [], _ => [id]
  | i :: L, u => (g.right i).flatMap fun j =>
    if u.testBit j.val then [] else
      (run g L (mark u j)).map (fun f => Function.update f i j)

structure Legal (g : Patch (Fin n)) (L : List (Fin n)) (u : ℕ)
    (f : Fin n → Fin n) : Prop where
  edge : ∀ k ∈ L, g.edge k (f k)
  free : ∀ k ∈ L, u.testBit (f k).val = false
  inj : ∀ k ∈ L, ∀ l ∈ L, f k = f l → k = l
  fixed : ∀ k ∉ L, f k = k

theorem step : f ∈ run g (i::L) u ↔
    ∃ j ∈ g.right i, u.testBit j.val = false ∧
      ∃ p ∈ run g L (mark u j), Function.update p i j = f := by
  rw [run,List.mem_flatMap]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  cases e : u.testBit j.val <;> simp

theorem insert (out : i ∉ L) (e : j ∈ g.right i) (v : u.testBit j.val = false)
    (h : Legal g L (mark u j) f) : Legal g (i::L) u (Function.update f i j) := by
  have n (k) (hk : k ∈ L) : k ≠ i := fun b => out (b ▸ hk)
  have off (k) (hk : k ∈ L) : Function.update f i j k = f k := Function.update_of_ne (n k hk) ..
  have d (k) (hk : k ∈ L) := mark_iff.mp (h.free k hk)
  constructor
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · rwa [Function.update_self]
    · rw [off _ hk];exact h.edge _ hk
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · rwa [Function.update_self]
    · rw [off _ hk];exact (d _ hk).1
  · intro k hk l hl eq
    rcases List.mem_cons.mp hk with rfl|xk <;> rcases List.mem_cons.mp hl with rfl|xl
    · rfl
    · rw [Function.update_self,off _ xl] at eq
      exact ((d _ xl).2 eq).elim
    · rw [Function.update_self,off _ xk] at eq
      exact ((d _ xk).2 eq.symm).elim
    · rw [off _ xk,off _ xl] at eq
      exact h.inj _ xk _ xl eq
  · intro k hk
    simp only [List.mem_cons,not_or] at hk
    rw [Function.update_of_ne hk.1,h.fixed _ hk.2]

theorem remove (out : i ∉ L) (h : Legal g (i::L) u f) :
    Legal g L (mark u (f i)) (Function.update f i i) := by
  have off (k) (hk : k ∈ L) : Function.update f i i k = f k :=
    Function.update_of_ne (show k ≠ i from fun b => out (b ▸ hk)) ..
  have add (k) (hk : k ∈ L) : k ∈ i::L := List.mem_cons_of_mem _ hk
  constructor
  · intro k hk
    rw [off _ hk]
    exact h.edge _ (add _ hk)
  · intro k hk
    rw [off _ hk,mark_iff]
    refine ⟨h.free _ (add _ hk),fun e => ?_⟩
    exact out ((h.inj i (by simp) _ (add _ hk) e).symm ▸ hk)
  · intro k hk l hl eq
    rw [off _ hk,off _ hl] at eq
    exact h.inj _ (add _ hk) _ (add _ hl) eq
  · intro k hk
    by_cases b : k = i
    · subst k; exact Function.update_self ..
    · rw [Function.update_of_ne b]
      exact h.fixed _ (by simp [b,hk])

theorem run_iff (nd : L.Nodup) : f ∈ run g L u ↔ Legal g L u f := by
  induction L generalizing f u with
  | nil =>
    simp only [run,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp,by simp,by simp,by simp⟩
    exact fun h => funext fun k => h.fixed k (by simp)
  | cons i L ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [step]
    constructor
    · rintro ⟨j,e,v,p,h,rfl⟩
      exact insert out e v ((ih rest).mp h)
    · intro h
      exact ⟨_,h.edge i (by simp),h.free i (by simp),_,
        (ih rest).mpr (remove out h),by simp⟩

assert_kernel_only run_iff
end TetraStereo.Clar.Search
