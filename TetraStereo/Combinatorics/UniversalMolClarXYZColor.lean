module

public import TetraStereo.Combinatorics.UniversalMolClarXYZSigns

@[expose] public section

/-! # Diagonal stripes of Pauli bases -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {i j : I}

def paint (p : Point) : Axis := Trio.stripe (p.2 - p.1)
def right (c : Chart E) (i : I) := paint (c.R i)
def left (c : Chart E) (j : I) := paint (south (c.L j))
def edge (c : Chart E) (z : Bits I) (i j : I) :=
  embed (bond (right c i) (left c j) (z (.inr i)) (z (.inl j)))

theorem paint_n (p : Point) : paint (north p) = Trio.next (paint p) := by
  simp [paint,north,show p.2 + 1 - p.1 = p.2 - p.1 + 1 by omega,Trio.stripe_add]
theorem paint_w (p : Point) : paint (west p) = Trio.next (paint p) := by
  simp [paint,west,show p.2 - (p.1 - 1) = p.2 - p.1 + 1 by omega,Trio.stripe_add]
theorem paint_s (p : Point) : paint (south p) = Trio.tip (paint p) := by
  have t : ∀ q, Trio.tip (Trio.next q) = q := by decide +kernel
  rw [←t (paint (south p)),←paint_n,ns]
theorem paint_e (p : Point) : paint (east p) = Trio.tip (paint p) := by
  rw [←paint_s];simp [paint,south,east,show p.2 - 1 - p.1 = p.2 - (p.1 + 1) by omega]

theorem colors (e : E i j) : right c i = left c j ↔ c.L j = north (c.R i) := by
  have n : ∀ q, q ≠ Trio.tip q ∧ q ≠ Trio.tip (Trio.tip q) := by decide +kernel
  rcases around (c.near i j e) with s|s|s
  · simp [right,left,s,paint_s,n,north,Prod.ext_iff]
  · rw [right,left,s,paint_s,paint_e];simp [n,east,north]
  simp [right,left,s,sn]

theorem zero_same {z : Bits I} (h : right c i = left c j)
    (eq : z (.inr i) = z (.inl j)) : edge c z i j = 0 := by
  rw [edge,(zeros _ _ _ _).mpr ⟨h,eq⟩,zero]

theorem away {z : Bits I} (n : z (.inr i) ≠ z (.inl j)) : edge c z i j ≠ 0 :=
  Four.nz (fun k => n ((zeros _ _ _ _).mp k).2)

def turn (z : Bits I) (i : Sites I) := Function.update z i (!z i)
theorem at_self (z : Bits I) (i : Sites I) : turn z i i = !z i := Function.update_self ..
theorem elsewhere (z : Bits I) {i j : Sites I} (n : i ≠ j) : turn z j i = z i :=
  Function.update_of_ne n _ _

assert_kernel_only colors
assert_kernel_only zero_same
assert_kernel_only away
end
end TetraStereo.Clar.XYZ
