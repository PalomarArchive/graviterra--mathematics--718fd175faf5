module

public import TetraStereo.Combinatorics.UniversalMolClarSearch

@[expose] public section

/-! # A cardinality formula for finite matching searches -/
namespace TetraStereo.Clar.Search
open Matching Equiv
variable {n : ℕ} {g : Patch (Fin n)} {L : List (Fin n)} {u : ℕ}
  {f : Fin n → Fin n} {i j : Fin n}

theorem unique (rows : ∀ i, (g.right i).Nodup) (nd : L.Nodup) :
    (run g L u).Nodup := by
  induction L generalizing u with
  | nil => simp [run]
  | cons i L ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [run,List.nodup_flatMap]
    constructor
    · intro j _
      split
      · simp
      apply List.Nodup.map_on _ (ih rest)
      intro a ha b hb eq
      funext k
      by_cases n : k = i
      · subst k
        rw [((run_iff rest).mp ha).fixed i out,((run_iff rest).mp hb).fixed i out]
      · simpa only [Function.update_of_ne n] using congrFun eq k
    · apply (rows i).pairwise_of_forall_ne
      intro j _ k _ ne
      simp only [Function.onFun,List.disjoint_iff_ne]
      split
      · simp
      split
      · simp
      intro a ha b hb eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ne (by simpa using congrFun eq i)

def all (g : Patch (Fin n)) := run g (List.finRange n) 0

theorem mem_all : f ∈ all g ↔ ∃ P : Drawing g.edge, (P.val : Fin n → Fin n) = f := by
  rw [all,run_iff (List.nodup_finRange n)]
  constructor
  · intro h
    have inj : Function.Injective f :=
      fun _ _ => h.inj _ (List.mem_finRange _) _ (List.mem_finRange _)
    let P := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    exact ⟨⟨P,fun k => h.edge k (List.mem_finRange _)⟩,rfl⟩
  · rintro ⟨P,rfl⟩
    exact ⟨fun i _ => P.property i,by simp,
      fun _ _ _ _ => fun e => P.val.injective e,by simp⟩

def number (g : Patch (Fin n)) : List (Fin n) → ℕ → ℕ
  | [], _ => 1
  | i::L, u => ((g.right i).map fun j =>
    if u.testBit j.val then 0 else number g L (mark u j)).sum

theorem length : (run g L u).length = number g L u := by
  induction L generalizing u with
  | nil => rfl
  | cons i L ih =>
    rw [run,number,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro j _
    split <;> simp [ih]

open scoped Classical in
theorem card (rows : ∀ i, (g.right i).Nodup) :
    Fintype.card (Drawing g.edge) = number g (List.finRange n) 0 := by
  let e (P : Drawing g.edge) : Fin n → Fin n := P.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (Equiv.ext (congrFun h))
  have eq : (Finset.univ.image e) = (all g).toFinset := by
    ext p
    simp [mem_all,e]
  rw [← length,← List.toFinset_card_of_nodup (unique rows (List.nodup_finRange n)),
    ← show Finset.univ.image e = (run g (List.finRange n) 0).toFinset from eq,
    Finset.card_image_of_injective _ inj,Finset.card_univ]

assert_kernel_only unique
assert_kernel_only mem_all
assert_kernel_only card
end TetraStereo.Clar.Search
