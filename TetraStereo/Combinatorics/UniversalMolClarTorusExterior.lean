module

public import TetraStereo.Combinatorics.UniversalMolClarTorusGraph

@[expose] public section

/-! # The complement of the cell chain is connected

Each tile uses a disjoint interval of five columns and fills a consecutive
segment of every column. Exchanging the two coordinates reverses the
dual orientations and reduces the argument to the row-convex certificate.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Hex (east west north south start finish)

variable {h : ℕ}

theorem tile_bounds (i : Fin h) :
    ∀ p ∈ tileCells i, -3 ≤ p.1 ∧ p.1 ≤ 1 ∧ -3 ≤ p.2 ∧ p.2 ≤ 1 := by
  unfold tileCells
  split <;> decide +kernel

theorem tile_vertical (i : Fin h) :
    ∀ p ∈ tileCells i, ∀ q ∈ tileCells i, p.1 = q.1 → p.2 < q.2 →
      north p ∈ tileCells i := by
  unfold tileCells
  split <;> decide +kernel

theorem same_column {i j : Fin h} {p q : Point} (a : p ∈ tileCells i)
    (b : q ∈ tileCells j) (e : (move i p).1 = (move j q).1) : i = j ∧ p.1 = q.1 := by
  have ai := tile_bounds _ _ a
  have bj := tile_bounds _ _ b
  dsimp [move] at e
  exact ⟨Fin.ext (by omega),by omega⟩

theorem vertical (h : ℕ) : Hex.ConvexRows ((cells h).image Prod.swap) := by
  intro u hu v hv eq lt
  obtain ⟨r,m,rfl⟩ := mem_image.mp hu
  obtain ⟨s,n,rfl⟩ := mem_image.mp hv
  obtain ⟨i,p,a,rfl⟩ := mem_cells.mp m
  obtain ⟨j,q,b,rfl⟩ := mem_cells.mp n
  obtain ⟨rfl,e⟩ := same_column a b eq
  exact mem_image.mpr ⟨_,mem_cells.mpr ⟨_,_,tile_vertical i p a q b e lt,rfl⟩,rfl⟩

private theorem bounded_box (h : ℕ) :
    ∀ p ∈ (cells h).image Prod.swap,
    -(5*(h:ℤ)+5) < p.1 ∧ p.1 < 5*(h:ℤ)+5 ∧ p.2 < 5*(h:ℤ)+5 := by
  intro u hu
  obtain ⟨v,m,rfl⟩ := mem_image.mp hu
  obtain ⟨i,p,a,rfl⟩ := mem_cells.mp m
  have b := tile_bounds _ _ a
  dsimp [move]
  omega

private theorem swap_near {r l : Point} (n : Neighbor l r) : Neighbor l.swap r.swap := by
  simp only [Neighbor,Prod.fst_swap,Prod.snd_swap] at n ⊢
  omega

private theorem swap_faces {r l : Point} (n : Neighbor l r) :
    start r.swap l.swap = (finish r l).swap ∧ finish r.swap l.swap = (start r l).swap := by
  have e : (east r).swap = north r.swap := rfl
  have f : (north r).swap = east r.swap := rfl
  rcases Hex.around n with a|a|a <;> simp [a,e,f] <;> first | rfl | exact ⟨rfl,rfl⟩

theorem exterior (h : ℕ) (u : Point → ℤ)
    (same : ∀ r l, Neighbor l r → start r l ∉ cells h → finish r l ∉ cells h →
      u (start r l) = u (finish r l))
    (p q : Point) (hp : p ∉ cells h) (hq : q ∉ cells h) : u p = u q := by
  have out {r : Point} (a : r ∉ cells h) : r.swap ∉ (cells h).image Prod.swap := by
    rintro m
    obtain ⟨s,b,e⟩ := mem_image.mp m
    exact a ((show s = r by simpa using congrArg Prod.swap e) ▸ b)
  refine Hex.outside_rows (vertical h) _ (bounded_box h)
    (fun r => u r.swap) ?_ p.swap q.swap (out hp) (out hq)
  intro r l n a b
  have s := same _ _ (swap_near n)
  rw [(swap_faces n).1,(swap_faces n).2] at s
  exact (s (fun m => b (mem_image.mpr ⟨_,m,Prod.swap_swap _⟩))
    (fun m => a (mem_image.mpr ⟨_,m,Prod.swap_swap _⟩))).symm

assert_kernel_only vertical
assert_kernel_only exterior
end
end TetraStereo.Clar.Torus
