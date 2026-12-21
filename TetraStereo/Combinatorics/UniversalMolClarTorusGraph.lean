module

public import TetraStereo.Combinatorics.UniversalMolClarDisks

@[expose] public section

/-! # A chain of fifty-site patches with hexagonal bridges

Adjacent copies differ by a translation of five lattice units. The two
additional edges between consecutive copies complete one hexagon using
six existing sites. No site is identified or added.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
abbrev Idx (h : ℕ) := Fin h × Circle.Site
abbrev Label (h : ℕ) := Fin h → Bool
abbrev State (h : ℕ) := Bits (Idx h)

def inside (h : ℕ) (r l : Idx h) : Prop :=
  r.1 = l.1 ∧ Patch50.G.edge r.2 l.2

def edge (h : ℕ) (r l : Idx h) : Prop :=
  inside h r l ∨
  (r.1.val+1 = l.1.val ∧ r.2 = 24 ∧ l.2 = 0) ∨
  (l.1.val+1 = r.1.val ∧ r.2 = 0 ∧ l.2 = 22)

variable {h : ℕ}

def move (j : Fin h) (p : Point) : Point := (p.1 + 5*j.val,p.2)

def bridge : Point := (1,-1)
def tileCells (j : Fin h) :=
  if j.val + 1 < h then insert bridge Patch50.cells else Patch50.cells

def cells (h : ℕ) : Finset Point := univ.biUnion fun j : Fin h => (tileCells j).image (move j)

theorem mem_cells {p : Point} :
    p ∈ cells h ↔ ∃ j : Fin h, ∃ q ∈ tileCells j, move j q = p := by
  simp [cells]

theorem tile_mem {j : Fin h} {p : Point} :
    p ∈ tileCells j ↔ p ∈ Patch50.cells ∨ p = bridge ∧ j.val+1 < h := by
  unfold tileCells
  split <;> simp_all [or_comm]

def InBand (y : ℤ) (p : Point) :=
  -3 ≤ p.1 ∧ p.1 ≤ 2 ∧ (p.1 = -3 → y ≤ p.2) ∧ (p.1 = 2 → p.2 < y)

theorem separate {y : ℤ} {p q : Point} {i j : Fin h}
    (a : InBand y p) (b : InBand y q) (e : move i p = move j q) : i = j ∧ p = q := by
  simp only [move,Prod.mk.injEq] at e
  unfold InBand at a b
  exact ⟨Fin.ext (by omega),Prod.ext (by omega) e.2⟩

theorem left_band : ∀ i, InBand 0 (Patch50.L i) := by unfold InBand;decide +kernel
theorem right_band : ∀ i, InBand (-1) (Patch50.R i) := by unfold InBand;decide +kernel

theorem translate_near (j : Fin h) {l r : Point} (n : Neighbor l r) :
    Neighbor (move j l) (move j r) := by
  simp only [Neighbor,move] at n ⊢
  omega

def chart (h : ℕ) : Chart (edge h) where
  L a := move a.1 (Patch50.L a.2)
  R a := move a.1 (Patch50.R a.2)
  li := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    obtain ⟨e₁,e₂⟩ := separate (left_band k) (left_band l) e
    exact Prod.ext e₁ (Patch50.chart.li e₂)
  ri := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    obtain ⟨e₁,e₂⟩ := separate (right_band k) (right_band l) e
    exact Prod.ext e₁ (Patch50.chart.ri e₂)
  near := by
    rintro ⟨i,k⟩ ⟨j,l⟩ t
    simp only [edge,inside] at t
    rcases t with ⟨rfl,w⟩|⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · exact translate_near i (Patch50.chart.near _ _ w)
    · change Neighbor (move j (-3,0)) (move i (1,0))
      exact .inr (.inl ⟨by simp only [move];omega,rfl⟩)
    · change Neighbor (move j (2,-1)) (move i (-3,-1))
      exact .inl ⟨by simp only [move];omega,rfl⟩

def interiorChart (h : ℕ) : Chart (inside h) :=
  ⟨(chart h).L,(chart h).R,(chart h).li,(chart h).ri,
    fun i j e => (chart h).near i j (.inl e)⟩

def stack (p : Fin h → Perm Circle.Site) : Perm (Idx h) where
  toFun x := (x.1,p x.1 x.2)
  invFun x := (x.1,(p x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem stack_apply (p : Fin h → Perm Circle.Site) (j : Fin h)
    (i : Circle.Site) : stack p (j,i) = (j,p j i) := rfl
@[simp] theorem stack_inverse (p : Fin h → Perm Circle.Site) (j : Fin h)
    (i : Circle.Site) : (stack p).symm (j,i) = (j,(p j).symm i) := rfl

theorem stack_inside {p : Fin h → Perm Circle.Site}
    (hp : ∀ j, Allowed Patch50.G.edge (p j)) : Allowed (inside h) (stack p) :=
  fun i => ⟨rfl,hp i.1 i.2⟩

theorem stack_allowed {p : Fin h → Perm Circle.Site}
    (hp : ∀ j, Allowed Patch50.G.edge (p j)) : Allowed (edge h) (stack p) :=
  fun i => .inl (stack_inside hp i)

theorem sites (h : ℕ) : Fintype.card (Sites (Idx h)) = 50*h := by
  simp [Sites,Idx,Circle.Site]
  omega

assert_kernel_only chart
assert_kernel_only stack_allowed
assert_kernel_only sites
end
end TetraStereo.Clar.Torus
