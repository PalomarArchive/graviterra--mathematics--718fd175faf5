module

public import TetraStereo.Combinatorics.UniversalMolClarTorusGraph

@[expose] public section

/-! # Exact cell boundaries on the translated chain

All six edges of a bridge face already have endpoints in its two
neighboring patches. Four edges are old ones and two join the patches.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Hex (east west north south start finish six)

variable {h : ℕ}

theorem offsets (j : Fin h) (p : Point) :
    move j (east p) = east (move j p) ∧ move j (north p) = north (move j p) ∧
    move j (west p) = west (move j p) ∧ move j (south p) = south (move j p) := by
  unfold move east north west south
  exact ⟨Prod.ext (by dsimp;omega) rfl,rfl,Prod.ext (by dsimp;omega) rfl,rfl⟩

theorem translateFaces (j : Fin h) {r l : Point} (nl : Neighbor l r) :
    start (move j r) (move j l) = move j (start r l) ∧
    finish (move j r) (move j l) = move j (finish r l) := by
  obtain ⟨a,b,c,d⟩ := offsets j r
  rcases Hex.around nl with e|e|e <;> simp [e,a,b,c,d]

theorem translateSix (j : Fin h) (p : Point) :
    six (move j p) = (six p).map (Prod.map (move j) (move j)) := by
  simp [six,(offsets j p).1,(offsets j p).2.1,(offsets j (east p)).2.1,
    (offsets j (north p)).1]

theorem across {i j : Fin h} (eq : i.val+1 = j.val) (y : ℤ) :
    move j (-3,y) = move i (2,y) :=
  Prod.ext (by dsimp [move];omega) rfl

theorem bridge_sites {i j : Fin h} (eq : i.val+1 = j.val) :
    (chart h).R (j,0) = east (move i bridge) ∧
    (chart h).L (j,0) = east (north (move i bridge)) := by
  have a := across eq (-1)
  have b := across eq 0
  change move j (-3,-1) = _ ∧ move j (-3,0) = _
  rw [a,b]
  constructor <;> exact Prod.ext (by dsimp [move,east,north,bridge];omega) rfl

theorem bridge_edges {i j : Fin h} (eq : i.val+1 = j.val) :
    edge h (i,24) (j,0) ∧ edge h (j,0) (i,22) :=
  ⟨.inr (.inl ⟨eq,rfl,rfl⟩),.inr (.inr ⟨eq,rfl,rfl⟩)⟩

theorem forward_faces {i j : Fin h} (eq : i.val+1 = j.val) :
    start ((chart h).R (i,24)) ((chart h).L (j,0)) = move i bridge ∧
    finish ((chart h).R (i,24)) ((chart h).L (j,0)) = move i (1,0) := by
  rw [(bridge_sites eq).2]
  change start (north (move i bridge)) _ = _ ∧ finish (north (move i bridge)) _ = _
  simp only [Hex.start₁,Hex.finish₁,Hex.sn]
  exact ⟨trivial,rfl⟩

theorem reverse_faces {i j : Fin h} (eq : i.val+1 = j.val) :
    start ((chart h).R (j,0)) ((chart h).L (i,22)) = move i bridge ∧
    finish ((chart h).R (j,0)) ((chart h).L (i,22)) = move i (2,-2) := by
  have e : (chart h).L (i,22) = east (move i bridge) :=
    Prod.ext (by change (2:ℤ) + 5*i.val = 1 + 5*i.val + 1;omega) rfl
  rw [e,(bridge_sites eq).1,Hex.start₀,Hex.finish₀,Hex.we]
  exact ⟨rfl,Prod.ext (by dsimp [move,east,south,bridge];omega) rfl⟩

private theorem bridge_full {i j : Fin h} (eq : i.val+1 = j.val) :
    ∀ w ∈ six (move i bridge),
    ∃ r l, edge h r l ∧ (chart h).R r = w.1 ∧ (chart h).L l = w.2 := by
  have e : (chart h).L (i,22) = east (move i bridge) :=
    Prod.ext (by change (2:ℤ) + 5*i.val = 1 + 5*i.val + 1;omega) rfl
  obtain ⟨a,b⟩ := bridge_sites eq
  have c : (chart h).L (j,0) = north (east (move i bridge)) := b
  intro w hw
  simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(i,20),(i,22),.inl ⟨rfl,by dsimp only [Patch.edge];decide +kernel⟩,rfl,e⟩
  · exact ⟨(i,20),(i,21),.inl ⟨rfl,by dsimp only [Patch.edge];decide +kernel⟩,rfl,rfl⟩
  · exact ⟨(j,0),(i,22),(bridge_edges eq).2,a,e⟩
  · exact ⟨(j,0),(j,0),.inl ⟨rfl,by dsimp only [Patch.edge];decide +kernel⟩,a,c⟩
  · exact ⟨(i,24),(i,21),.inl ⟨rfl,by dsimp only [Patch.edge];decide +kernel⟩,rfl,rfl⟩
  · exact ⟨(i,24),(j,0),(bridge_edges eq).1,rfl,b⟩

theorem bridge_mem {i j : Fin h} (eq : i.val+1 = j.val) :
    move i bridge ∈ cells h :=
  mem_cells.mpr ⟨i,bridge,tile_mem.mpr (.inr ⟨rfl,eq.symm ▸ j.isLt⟩),rfl⟩

theorem local_mem (i : Fin h) {p : Point} (m : p ∈ Patch50.cells) :
    move i p ∈ cells h := mem_cells.mpr ⟨i,p,tile_mem.mpr (.inl m),rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem base_cells : Hex.BoundaryCells Patch50.chart Patch50.cells := by
  unfold Hex.BoundaryCells
  constructor <;> unfold Patch.edge <;> decide +kernel

theorem boundaries (h : ℕ) : Hex.BoundaryCells (chart h) (cells h) := by
  constructor
  · intro p hp w hw
    obtain ⟨i,q,m,rfl⟩ := mem_cells.mp hp
    rcases tile_mem.mp m with m|⟨rfl,lt⟩
    · rw [translateSix] at hw
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
      obtain ⟨r,l,rl,a,b⟩ := base_cells.1 _ m y hy
      exact ⟨(i,r),(i,l),.inl ⟨rfl,rl⟩,congrArg (move i) a,congrArg (move i) b⟩
    · exact bridge_full (j := ⟨_,lt⟩) rfl w hw
  · rintro ⟨i,r⟩ ⟨j,l⟩ e
    simp only [edge,inside] at e
    rcases e with ⟨rfl,rl⟩|⟨eq,rfl,rfl⟩|⟨eq,rfl,rfl⟩
    · obtain ⟨a,b⟩ := translateFaces i (Patch50.chart.near r l rl)
      rcases base_cells.2 r l rl with t|t
      · exact .inl (a.symm ▸ local_mem i t)
      · exact .inr (b.symm ▸ local_mem i t)
    · exact .inl ((forward_faces eq).1.symm ▸ bridge_mem eq)
    · exact .inl ((reverse_faces eq).1.symm ▸ bridge_mem eq)

assert_kernel_only boundaries
end
end TetraStereo.Clar.Torus
