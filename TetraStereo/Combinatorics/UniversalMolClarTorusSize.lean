module

public import TetraStereo.Combinatorics.UniversalMolClarTorusExterior

@[expose] public section

/-! # Exact numbers of vertices, edges and cells

A join adds one face and two edges. The count includes the empty chain,
with natural subtraction in the expression for the number of joins.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {h : ℕ}

theorem join_count (h : ℕ) :
    (univ.filter fun i : Fin h => i.val+1 < h).card = h-1 := by
  rw [← Fintype.card_fin (h-1),← card_univ]
  refine card_bij (fun i m => (⟨i.val,by have := (mem_filter.mp m).2;omega⟩ : Fin (h-1))) ?_ ?_ ?_
  · intros;exact mem_univ _
  · exact fun _ _ _ _ e => Fin.ext (congrArg (fun q : Fin (h-1) => q.val) e)
  · intro j _
    exact ⟨⟨j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,Fin.ext rfl⟩

theorem tile_size (i : Fin h) :
    ((tileCells i).image (move i)).card = 17 + if i.val+1 < h then 1 else 0 := by
  have inj : Function.Injective (move i) := by
    intro p q e
    simp only [move,Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  rw [card_image_of_injective _ inj,tileCells]
  split <;> decide +kernel

theorem cell_count (h : ℕ) : (cells h).card = 17*h+(h-1) := by
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin h)))
      (fun j : Fin h => (tileCells j).image (move j)) := by
    intro i _ j _ n
    apply disjoint_left.mpr
    intro u a b
    obtain ⟨p,m,rfl⟩ := mem_image.mp a
    obtain ⟨q,t,e⟩ := mem_image.mp b
    exact n (same_column m t (congrArg Prod.fst e.symm)).1
  rw [cells,card_biUnion dis]
  simp only [tile_size,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter,join_count,Nat.mul_comm,Nat.cast_id]

abbrev Links (h : ℕ) := {i : Fin h // i.val+1 < h}
abbrev EdgeLabels (h : ℕ) := (Fin h × Hex.Edge Patch50.G.edge) ⊕ Links h ⊕ Links h

def nextTile (p : Links h) : Fin h := ⟨p.val.val+1,p.property⟩

def edgeAt : EdgeLabels h → Hex.Edge (edge h)
  | .inl (i,e) => Hex.edge (i,Hex.R e) (i,Hex.L e) (.inl ⟨rfl,e.property⟩)
  | .inr (.inl p) => Hex.edge (p.val,24) (nextTile p,0) (.inr (.inl ⟨rfl,rfl,rfl⟩))
  | .inr (.inr p) => Hex.edge (nextTile p,0) (p.val,22) (.inr (.inr ⟨rfl,rfl,rfl⟩))

theorem labels_bijective (h : ℕ) : Function.Bijective (edgeAt (h := h)) := by
  constructor
  · rintro (⟨i,a⟩|p|p) (⟨j,b⟩|q|q) e
    all_goals
      have r := congrArg Hex.R e
      have l := congrArg Hex.L e
      simp only [edgeAt,Hex.R,Hex.L,Hex.edge,Prod.mk.injEq] at r l
    · exact congrArg Sum.inl (Prod.ext r.1 (Hex.ext_edge r.2 l.2))
    · have u := congrArg Fin.val (r.1.symm.trans l.1)
      dsimp [nextTile] at u
      omega
    · have u := congrArg Fin.val (l.1.symm.trans r.1)
      dsimp [nextTile] at u
      omega
    · have u := congrArg Fin.val (r.1.trans l.1.symm)
      dsimp [nextTile] at u
      omega
    · rw [Subtype.ext r.1]
    · exact (show (24 : Circle.Site) ≠ 0 by decide) r.2 |>.elim
    · have u := congrArg Fin.val (l.1.trans r.1.symm)
      dsimp [nextTile] at u
      omega
    · exact (show (0 : Circle.Site) ≠ 24 by decide) r.2 |>.elim
    · rw [Subtype.ext l.1]
  · rintro ⟨⟨⟨i,r⟩,⟨j,l⟩⟩,e⟩
    simp only [edge,inside] at e
    rcases e with ⟨rfl,a⟩|⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · exact ⟨.inl (i,Hex.edge r l a),rfl⟩
    · exact ⟨.inr (.inl ⟨i,by omega⟩),Hex.ext_edge rfl (Prod.ext (Fin.ext u) rfl)⟩
    · exact ⟨.inr (.inr ⟨j,by omega⟩),Hex.ext_edge (Prod.ext (Fin.ext u) rfl) rfl⟩

local instance baseEdgeSized : DecidableRel Patch50.G.edge :=
  fun i j => inferInstanceAs (Decidable (j ∈ Patch50.G.right i))

private theorem base_size : Fintype.card (Hex.Edge Patch50.G.edge) = 66 := by
  rw [Fintype.card_subtype]
  decide +kernel

theorem edge_count (h : ℕ) : Fintype.card (Hex.Edge (edge h)) = 66*h+2*(h-1) := by
  rw [← Fintype.card_congr (Equiv.ofBijective edgeAt (labels_bijective h))]
  have s : Fintype.card (Links h) = h-1 := by rw [Fintype.card_subtype,join_count]
  simp only [EdgeLabels,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,base_size,s]
  omega

theorem euler (h : ℕ) (pos : 0 < h) :
    Fintype.card (Sites (Idx h)) + (cells h).card =
      Fintype.card (Hex.Edge (edge h)) + 1 := by
  rw [sites,cell_count,edge_count]
  omega

assert_kernel_only cell_count
assert_kernel_only edge_count
assert_kernel_only euler
end
end TetraStereo.Clar.Torus
