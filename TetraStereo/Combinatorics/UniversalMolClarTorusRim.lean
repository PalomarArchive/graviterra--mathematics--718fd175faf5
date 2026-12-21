module

public import TetraStereo.Combinatorics.UniversalMolClarTorusCells
public import TetraStereo.Combinatorics.UniversalMolClarTorusExterior

@[expose] public section

/-! # Stable rim edges under translation and gluing

An exposed local edge need only survive hypothetical maximal tiles
on either side. No other tile can reach either of its incident cells.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Relation
open Hex (Rim net start finish face)

variable {h : ℕ}

def padded : Finset Point :=
  let b := insert bridge Patch50.cells
  b ∪ b.image (fun p => (p.1-5,p.2)) ∪ b.image (fun p => (p.1+5,p.2))

theorem local_cover (i : Fin h) {p : Point} (lo : -4 ≤ p.1) (hi : p.1 ≤ 2)
    (m : move i p ∈ cells h) : p ∈ padded := by
  obtain ⟨j,q,a,e⟩ := mem_cells.mp m
  have b := tile_bounds j _ a
  have g : q ∈ insert bridge Patch50.cells := by
    rcases tile_mem.mp a with a|⟨rfl,_⟩ <;> simp [a]
  simp only [move,Prod.mk.injEq] at e
  rcases lt_trichotomy j.val i.val with lt|eq|gt
  · exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨q,g,Prod.ext (by dsimp;omega) e.2⟩))
  · have eq' : p = q := Prod.ext (by omega) e.2.symm
    exact mem_union_left _ (mem_union_left _ (eq'.symm ▸ g))
  · exact mem_union_right _ (mem_image.mpr ⟨q,g,Prod.ext (by dsimp;omega) e.2⟩)

private theorem transfer (i : Fin h) {r l : Circle.Site} (a : Patch50.G.edge r l)
    (x : start (Patch50.R r) (Patch50.L l) ∉ padded ∨
      finish (Patch50.R r) (Patch50.L l) ∉ padded) :
    start ((chart h).R (i,r)) ((chart h).L (i,l)) ∉ cells h ∨
      finish ((chart h).R (i,r)) ((chart h).L (i,l)) ∉ cells h := by
  have n : Neighbor (Patch50.L l) (Patch50.R r) := Patch50.chart.near r l a
  obtain ⟨s,t⟩ := translateFaces i n
  have band := right_band r
  unfold InBand at band
  change start (move i (Patch50.R r)) (move i (Patch50.L l)) ∉ _ ∨
    finish (move i (Patch50.R r)) (move i (Patch50.L l)) ∉ _
  rw [s,t]
  rcases x with x|x
  · apply Or.inl
    intro m
    apply x
    refine local_cover i ?_ ?_ m <;> unfold start <;>
      split_ifs <;> (try dsimp [Hex.west,Hex.south]) <;> omega
  · apply Or.inr
    intro m
    apply x
    refine local_cover i ?_ ?_ m <;> unfold finish <;>
      split_ifs <;> (try dsimp [Hex.west,Hex.south]) <;> omega

def place (i : Fin h) : Sites Circle.Site → Sites (Idx h) :=
  Sum.map (Prod.mk i) (Prod.mk i)

theorem liftPath {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (preserve : ∀ x y, r x y → s (f x) (f y)) {x y : A}
    (p : EqvGen r x y) : EqvGen s (f x) (f y) := by
  induction p with
  | rel x y e => exact .rel _ _ (preserve _ _ e)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ a b => exact .trans _ _ _ a b

abbrev OnRim (h : ℕ) := EqvGen (Rim (net (chart h) (cells h)))

theorem liftRim (i : Fin h) {x y : Sites Circle.Site}
    (p : EqvGen (Rim (net Patch50.chart padded)) x y) :
    OnRim h (place i x) (place i y) := by
  refine liftPath _ ?_ p
  rintro _ _ ⟨⟨⟨r,l⟩,e⟩,x,rfl,rfl⟩
  refine ⟨Hex.edge (i,r) (i,l) (.inl ⟨rfl,e⟩),?_,rfl,rfl⟩
  exact (by simpa [net] using! transfer i e (by simpa [net] using! x))

theorem forward_rim {i j : Fin h} (eq : i.val+1 = j.val) :
    OnRim h (.inr (i,24)) (.inl (j,0)) := by
  refine .symm _ _ (.rel _ _ ⟨Hex.edge _ _ (bridge_edges eq).1,.inr ?_,rfl,rfl⟩)
  simp only [net,Hex.edge_R,Hex.edge_L,Hex.face_none,(forward_faces eq).2]
  exact fun m => (show (1,0) ∉ padded by decide +kernel)
    (local_cover i (by decide) (by decide) m)

theorem reverse_rim {i j : Fin h} (eq : i.val+1 = j.val) :
    OnRim h (.inl (i,22)) (.inr (j,0)) := by
  refine .rel _ _ ⟨Hex.edge _ _ (bridge_edges eq).2,.inr ?_,rfl,rfl⟩
  simp only [net,Hex.edge_R,Hex.edge_L,Hex.face_none,(reverse_faces eq).2]
  exact fun m => (show (2,-2) ∉ padded by decide +kernel)
    (local_cover i (by decide) (by decide) m)

theorem initial_rim (i : Fin h) (e : i.val = 0) :
    OnRim h (.inr (i,0)) (.inl (i,0)) := by
  have a : edge h (i,0) (i,0) := .inl ⟨rfl,by dsimp only [Patch.edge];decide +kernel⟩
  refine .symm _ _ (.rel _ _ ⟨Hex.edge _ _ a,.inr ?_,rfl,rfl⟩)
  change face _ (finish (move i (-3,-1)) (Hex.north (move i (-3,-1)))) = none
  rw [Hex.finish₂,Hex.face_none]
  intro m
  obtain ⟨j,p,u,eq⟩ := mem_cells.mp m
  have b := tile_bounds _ _ u
  simp only [Hex.west,move,Prod.mk.injEq] at eq
  omega

assert_kernel_only liftRim
assert_kernel_only forward_rim
assert_kernel_only reverse_rim
assert_kernel_only initial_rim
end
end TetraStereo.Clar.Torus
