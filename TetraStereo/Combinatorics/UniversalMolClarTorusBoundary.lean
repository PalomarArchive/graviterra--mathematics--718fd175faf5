module

public import TetraStereo.Combinatorics.UniversalMolClarTorusRim

@[expose] public section

/-! # The two exposed paths on every tile form a common boundary walk

The lower joins the right root to left vertex 22. The upper joins right
vertex 24 to the left root. Exposed bridge edges extend both paths to
the next tile. The left end of the first tile joins the two paths.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Relation
open Hex (deg)

local instance baseEdgeBoundary : DecidableRel Patch50.G.edge :=
  fun i j => inferInstanceAs (Decidable (j ∈ Patch50.G.right i))

def bottom : List (Sites Circle.Site) :=
  [.inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 3, .inr 6, .inl 8, .inr 11, .inl 13, .inr 16, .inl 18, .inr 21, .inl 22]
def top : List (Sites Circle.Site) :=
  [.inr 24, .inl 24, .inr 23, .inl 23, .inr 22, .inl 19, .inr 17, .inl 14, .inr 12, .inl 9, .inr 7, .inl 4, .inr 3, .inl 0]

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem local_walks :
    Hex.walk Patch50.chart padded bottom = true ∧
    Hex.walk Patch50.chart padded top = true := by decide +kernel

theorem off_left : ∀ l, Sum.inl l ∈ bottom ∨ Sum.inl l ∈ top ∨
    l ≠ 0 ∧ l ≠ 22 ∧ (univ.filter fun i => Patch50.G.edge i l).card = 3 := by
  simp only [← List.mem_toFinset]
  decide +kernel

theorem off_right : ∀ r, Sum.inr r ∈ bottom ∨ Sum.inr r ∈ top ∨
    r ≠ 0 ∧ r ≠ 24 ∧ (univ.filter fun i => Patch50.G.edge r i).card = 3 := by
  simp only [← List.mem_toFinset]
  decide +kernel

variable {h : ℕ}

theorem degree_left (i : Fin h) (l : Circle.Site) (a : l ≠ 0) (b : l ≠ 22) :
    deg (edge h) (.inl (i,l)) = (univ.filter fun r => Patch50.G.edge r l).card := by
  rw [Hex.degree_L]
  symm
  refine card_bij (fun r _ => (i,r)) ?_ ?_ ?_
  · exact fun r hr => mem_filter.mpr ⟨mem_univ _,.inl ⟨rfl,(mem_filter.mp hr).2⟩⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  · rintro ⟨j,r⟩ m
    have e := (mem_filter.mp m).2
    simp only [edge,inside,a,b,and_false,or_false] at e
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,e.2⟩,Prod.ext e.1.symm rfl⟩

theorem degree_right (i : Fin h) (r : Circle.Site) (a : r ≠ 0) (b : r ≠ 24) :
    deg (edge h) (.inr (i,r)) = (univ.filter fun l => Patch50.G.edge r l).card := by
  rw [Hex.degree_R]
  symm
  refine card_bij (fun l _ => (i,l)) ?_ ?_ ?_
  · exact fun l hl => mem_filter.mpr ⟨mem_univ _,.inl ⟨rfl,(mem_filter.mp hl).2⟩⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  · rintro ⟨j,l⟩ m
    have e := (mem_filter.mp m).2
    simp only [edge,inside,a,b,false_and,and_false,or_false] at e
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,e.2⟩,Prod.ext e.1 rfl⟩

theorem bottom_reach (i : Fin h) {v : Sites Circle.Site} (m : v ∈ bottom) :
    OnRim h (.inr (i,0)) (place i v) :=
  liftRim i (Hex.along_walk (v := .inr 0) local_walks.1 m)

theorem top_reach (i : Fin h) {v : Sites Circle.Site} (m : v ∈ top) :
    OnRim h (.inr (i,24)) (place i v) :=
  liftRim i (Hex.along_walk (v := .inr 24) local_walks.2 m)

theorem chain_anchors (j : Fin (h+1)) :
    OnRim (h+1) (.inr (0,0)) (.inr (j,0)) ∧
    OnRim (h+1) (.inr (0,0)) (.inr (j,24)) := by
  have right_end (i : Fin (h+1)) : OnRim (h+1) (.inr (i,0)) (.inl (i,22)) :=
    bottom_reach i (v := .inl 22) (by simp only [← List.mem_toFinset];decide +kernel)
  have left_end (i : Fin (h+1)) : OnRim (h+1) (.inl (i,0)) (.inr (i,24)) :=
    .symm _ _ (top_reach i (v := .inl 0) (by simp only [← List.mem_toFinset];decide +kernel))
  induction j using Fin.induction with
  | zero => exact ⟨.refl _,.trans _ _ _ (initial_rim _ rfl) (left_end _)⟩
  | succ i ih =>
    have e : i.castSucc.val + 1 = i.succ.val := rfl
    exact ⟨.trans _ _ _ ih.1 (.trans _ _ _ (right_end _) (reverse_rim e)),
      .trans _ _ _ ih.2 (.trans _ _ _ (forward_rim e) (left_end _))⟩

theorem noncubic (v : Sites (Idx (h+1))) (ne : deg (edge (h+1)) v ≠ 3) :
    OnRim (h+1) (.inr (0,0)) v := by
  rcases v with ⟨i,l⟩|⟨i,r⟩
  · rcases off_left l with m|m|⟨a,b,c⟩
    · exact .trans _ _ _ (chain_anchors i).1 (bottom_reach i m)
    · exact .trans _ _ _ (chain_anchors i).2 (top_reach i m)
    · exact (ne ((degree_left i l a b).trans c)).elim
  · rcases off_right r with m|m|⟨a,b,c⟩
    · exact .trans _ _ _ (chain_anchors i).1 (bottom_reach i m)
    · exact .trans _ _ _ (chain_anchors i).2 (top_reach i m)
    · exact (ne ((degree_right i r a b).trans c)).elim

theorem solid (h : ℕ) : Hex.Solid (chart h) (cells h) := by
  refine ⟨Hex.cells_of_check (boundaries h),exterior h,?_⟩
  cases h with
  | zero => rintro (⟨i,_⟩|⟨i,_⟩) <;> exact Fin.elim0 i
  | succ h =>
    intro v w nv nw
    exact .trans _ _ _ (.symm _ _ (noncubic v nv)) (noncubic w nw)

assert_kernel_only local_walks
assert_kernel_only solid
end
end TetraStereo.Clar.Torus
