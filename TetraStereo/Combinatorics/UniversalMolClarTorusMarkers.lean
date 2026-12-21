module

public import TetraStereo.Combinatorics.UniversalMolClarTorusGraph

@[expose] public section

/-! # A seven-site transversal for all hexagons in the chain

Project to a single tile, retaining both kinds of crossing edges.
The tile displacement depends on the projected edge alone. Hence a
projected non-backtracking walk still does not backtrack. A small
finite check shows that seven vertices meet every projected six-cycle.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped ComplexConjugate
noncomputable section
open Circle (Site)

def marks : Finset (Sites Site) := {.inr 4,.inl 21,.inl 7,.inr 8,.inr 14,.inl 18,.inr 18}

theorem mark_count : marks.card = 7 := by decide +kernel

def nextLeft (i : Site) : List Site :=
  if i = 24 then 0 :: Patch50.G.right i else
  if i = 0 then 22 :: Patch50.G.right i else Patch50.G.right i

def nextRight (l : Site) : List Site :=
  if l = 0 then 24 :: Patch50.G.left l else
  if l = 22 then 0 :: Patch50.G.left l else Patch50.G.left l

def shift (r l : Site) : ℤ :=
  if r = 24 ∧ l = 0 then 1 else if r = 0 ∧ l = 22 then -1 else 0

private theorem base_shift : ∀ i, ∀ j ∈ Patch50.G.right i,
    j ∈ nextLeft i ∧ i ∈ nextRight j ∧ shift i j = 0 := by
  decide +kernel

variable {h : ℕ} {r l : Idx h}

theorem projected (e : edge h r l) :
    l.2 ∈ nextLeft r.2 ∧ r.2 ∈ nextRight l.2 ∧
      (l.1.val : ℤ) = r.1.val + shift r.2 l.2 := by
  rcases e with ⟨eq,a⟩|⟨eq,a,b⟩|⟨eq,a,b⟩
  · obtain ⟨x,y,z⟩ := base_shift _ _ a
    exact ⟨x,y,by rw [eq,z,add_zero]⟩
  · rw [a,b]
    exact ⟨by decide +kernel,by decide +kernel,by rw [show shift 24 0 = 1 by rfl];omega⟩
  · rw [a,b]
    exact ⟨by decide +kernel,by decide +kernel,by rw [show shift 0 22 = -1 by rfl];omega⟩

theorem right_distinct {s : Idx h} (e : edge h r l) (f : edge h s l) (n : r ≠ s) :
    r.2 ≠ s.2 := by
  intro m
  have a := (projected e).2.2
  have b := (projected f).2.2
  rw [m] at a
  exact n (Prod.ext (Fin.ext (by omega)) m)

theorem left_distinct {k : Idx h} (e : edge h r l) (f : edge h r k) (n : l ≠ k) :
    l.2 ≠ k.2 := by
  intro m
  have a := (projected e).2.2
  have b := (projected f).2.2
  rw [m] at a
  exact n (Prod.ext (Fin.ext (by omega)) m)

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
theorem mark_check : ∀ i, Sum.inr i ∉ marks →
    ∀ a ∈ nextLeft i, Sum.inl a ∉ marks →
    ∀ j ∈ nextRight a, i ≠ j → Sum.inr j ∉ marks →
    ∀ b ∈ nextLeft j, a ≠ b → Sum.inl b ∉ marks →
    ∀ k ∈ nextRight b, j ≠ k → Sum.inr k ∉ marks →
    ∀ c ∈ nextLeft k, b ≠ c → Sum.inl c ∉ marks →
    i ∈ nextRight c → k ≠ i → c ≠ a → False := by
  decide +kernel

theorem marked {i j k a b c : Idx h}
    (ia : edge h i a) (ja : edge h j a) (jb : edge h j b)
    (kb : edge h k b) (kc : edge h k c) (ic : edge h i c)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    Sum.inr i.2 ∈ marks ∨ Sum.inl a.2 ∈ marks ∨ Sum.inr j.2 ∈ marks ∨
    Sum.inl b.2 ∈ marks ∨ Sum.inr k.2 ∈ marks ∨ Sum.inl c.2 ∈ marks := by
  by_contra! miss
  obtain ⟨u,v,w,x,y,z⟩ := miss
  exact mark_check _ u _ (projected ia).1 v _ (projected ja).2.1
    (right_distinct ia ja ij) w _ (projected jb).1 (left_distinct ja jb ab) x _
    (projected kb).2.1 (right_distinct jb kb jk) y _ (projected kc).1
    (left_distinct kb kc bc) z (projected ic).2.1 (right_distinct kc ic ki)
    (left_distinct ic ia ca)

assert_kernel_only mark_count
assert_kernel_only mark_check
assert_kernel_only marked
end
end TetraStereo.Clar.Torus
