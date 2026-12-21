module

public import TetraStereo.Combinatorics.UniversalMolClarConvex
public import TetraStereo.Combinatorics.UniversalMolClarBudget

@[expose] public section

/-! # A finite test for a solid coordinate presentation

The exterior is certified by contiguous rows. A walk along exposed
edges visits all noncubic vertices. Both witnesses are sufficient
conditions, so this test need not accept every hexagonal disk.
-/
namespace TetraStereo.Clar.Hex
open Finset Relation

def six (p : Point) : List (Point × Point) :=
  [(p,east p),(p,north p),(east p,east p),(east p,north (east p)),
   (north p,north p),(north p,east (north p))]

variable {I : Type*} {E : I → I → Prop} {a : Chart E} {B : Finset Point}

def BoundaryCells (a : Chart E) (B : Finset Point) :=
  (∀ p ∈ B, ∀ w ∈ six p, ∃ i j, E i j ∧ a.R i = w.1 ∧ a.L j = w.2) ∧
    ∀ i j, E i j → start (a.R i) (a.L j) ∈ B ∨ finish (a.R i) (a.L j) ∈ B

theorem cells_of_check (b : BoundaryCells a B) (r l : Point) (n : Neighbor l r) :
    (start r l ∈ B ∨ finish r l ∈ B) ↔
      ∃ e : Edge E, a.R (R e) = r ∧ a.L (L e) = l := by
  constructor
  · have give (p : Point) (h : p ∈ B) (inCell : (r,l) ∈ six p) :
        ∃ e : Edge E, a.R (R e) = r ∧ a.L (L e) = l := by
      obtain ⟨i,j,ij,x,y⟩ := b.1 _ h _ inCell
      exact ⟨edge i j ij,x,y⟩
    intro h
    apply give (if start r l ∈ B then start r l else finish r l)
    · split
      · assumption
      · exact h.resolve_left (by assumption)
    · split <;> rcases around n with e|e|e <;> simp [six,e]
  · rintro ⟨e,rfl,rfl⟩
    exact b.2 _ _ e.property

variable [Fintype I] [DecidableRel E]

theorem degree_L (l : I) :
    deg E (.inl l) = (univ.filter fun i => E i l).card := by
  classical
  unfold deg
  refine card_bij (fun e _ => R e) ?_ ?_ ?_
  · intro e he
    have eq : l = L e := by simpa [star] using (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [eq];exact e.property⟩
  · intro e he d hd eq
    have x : l = L e := by simpa [star] using (mem_filter.mp he).2
    have y : l = L d := by simpa [star] using (mem_filter.mp hd).2
    exact ext_edge eq (x.symm.trans y)
  · intro i hi
    exact ⟨edge i l (mem_filter.mp hi).2, by simp [star],rfl⟩

theorem degree_R (r : I) :
    deg E (.inr r) = (univ.filter fun j => E r j).card := by
  classical
  unfold deg
  refine card_bij (fun e _ => L e) ?_ ?_ ?_
  · intro e he
    have eq : r = R e := by simpa [star] using (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [eq];exact e.property⟩
  · intro e he d hd eq
    have x : r = R e := by simpa [star] using (mem_filter.mp he).2
    have y : r = R d := by simpa [star] using (mem_filter.mp hd).2
    exact ext_edge (x.symm.trans y) eq
  · intro j hj
    exact ⟨edge r j (mem_filter.mp hj).2, by simp [star],rfl⟩

def exposed (a : Chart E) (B : Finset Point) (r l : I) : Bool :=
  decide (E r l ∧ (start (a.R r) (a.L l) ∉ B ∨ finish (a.R r) (a.L l) ∉ B))

def link (a : Chart E) (B : Finset Point) : I ⊕ I → I ⊕ I → Bool
  | .inl l, .inr r | .inr r, .inl l => exposed a B r l
  | _, _ => false

def walk (a : Chart E) (B : Finset Point) : List (I ⊕ I) → Bool
  | x::y::xs => link a B x y && walk a B (y::xs)
  | _ => true

omit [Fintype I] in
theorem rim {r l : I} (ok : exposed a B r l = true) : Rim (net a B) (.inl l) (.inr r) := by
  obtain ⟨h,x⟩ := of_decide_eq_true ok
  exact ⟨edge r l h,by simpa [net] using x,rfl,rfl⟩

omit [Fintype I] in
theorem along_walk {v w : I ⊕ I} {t : List (I ⊕ I)}
    (ok : walk a B (v::t) = true) (mem : w ∈ v::t) : EqvGen (Rim (net a B)) v w := by
  induction t generalizing v with
  | nil =>
    rw [List.mem_singleton.mp mem]
    exact .refl _
  | cons y t ih =>
    rw [walk,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .refl _
    refine .trans _ y _ ?_ (ih ok.2 mem)
    cases v <;> cases y
    · exact (Bool.false_ne_true ok.1).elim
    · exact .rel _ _ (rim ok.1)
    · exact .symm _ _ (.rel _ _ (rim ok.1))
    · exact (Bool.false_ne_true ok.1).elim

theorem certify (t : List (I ⊕ I)) (N : ℤ) (cells : BoundaryCells a B)
    (rows : ConvexRows B) (box : ∀ p ∈ B, -N < p.1 ∧ p.1 < N ∧ p.2 < N)
    (ok : walk a B t = true)
    (left : ∀ l, Sum.inl l ∈ t ∨ (univ.filter fun i => E i l).card = 3)
    (right : ∀ r, Sum.inr r ∈ t ∨ (univ.filter fun j => E r j).card = 3) :
    Solid a B := by
  refine ⟨cells_of_check cells,outside_rows rows N box,?_⟩
  have all (v : I ⊕ I) (hv : deg E v ≠ 3) : v ∈ t := by
    cases v with
    | inl l => rw [degree_L] at hv; exact (left l).resolve_right hv
    | inr r => rw [degree_R] at hv; exact (right r).resolve_right hv
  intro v w hv hw
  have u := all v hv
  have s := all w hw
  cases t with
  | nil => simp at u
  | cons p xs => exact .trans _ p _ (.symm _ _ (along_walk ok u)) (along_walk ok s)

assert_kernel_only certify
end TetraStereo.Clar.Hex
