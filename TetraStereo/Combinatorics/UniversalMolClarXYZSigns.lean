module

public import TetraStereo.Combinatorics.UniversalMolClarTrioGeometry

@[expose] public section

/-! # Local spin identities for the Pauli X, Y and Z experiment

The labels are in cyclic order Z, X, Y. Entries are unnormalized
bra coordinates. All phase tests are exact in the Gaussian integers.
-/
namespace TetraStereo.Clar.XYZ
open Four
open scoped ComplexConjugate
abbrev Axis := Fin 3
def slope (p : Axis) : G := if p = 0 then (0,0) else if p = 1 then (1,0) else (0,1)
def spin (p : Axis) := cell (slope p)
def bond (p q : Axis) (x y : Bool) : G :=
  gm (spin q y false) (spin p x true) - gm (spin q y true) (spin p x false)

def quotient (b a : G) : G :=
  if a = b then (1,0) else if a = -b then (-1,0)
  else if a = gm (0,1) b then (0,1) else (0,-1)
def mark (p q : Axis) (x y : Bool) :=
  quotient (bond p q x y) (bond p q x (!y))

theorem zeros : ∀ p q x y, bond p q x y = 0 ↔ p = q ∧ x = y := by decide +kernel
theorem edge_swap : ∀ p q x y, bond p q x y = -bond q p y x := by decide +kernel
theorem self_flip : ∀ p x y, bond p p (!x) (!y) = -bond p p x y := by decide +kernel
theorem flip : ∀ p q x y, p ≠ q →
    bond p q x (!y) = gm (mark p q x y) (bond p q x y) := by decide +kernel
theorem unit : ∀ p q x y, gm (mark p q x y) (gs (mark p q x y)) = (1,0) := by decide +kernel
theorem opposite : ∀ p q x y, p ≠ q →
    gm (mark p q x y) (mark p q x (!y)) = (1,0) := by decide +kernel
theorem exchange : ∀ p q r x y b, p ≠ q → q ≠ r → p ≠ r →
    gm (mark p q x b) (gs (mark r q y b)) = -gm (mark r q y b) (gs (mark p q x b)) := by
  decide +kernel
theorem consecutive : ∀ p q r x y a b, p ≠ q → q ≠ r → p ≠ r →
    gs (gm (mark p q x a) (mark r q y b)) = -gm (mark p q x a) (mark r q y b) := by
  decide +kernel

theorem neg (z : G) : embed (-z) = -embed z := by
  apply Complex.ext <;> simp [embed]

theorem one : embed (1,0) = 1 := by apply Complex.ext <;> simp [embed]
theorem zero : embed 0 = 0 := by apply Complex.ext <;> simp [embed]

def phase (p q : Axis) (x y : Bool) := embed (mark p q x y)
theorem normalized (p q : Axis) (x y : Bool) :
    phase p q x y * conj (phase p q x y) = 1 := by
  rw [phase,←adj,←mul,unit,one]
theorem nz (p q : Axis) (x y : Bool) : phase p q x y ≠ 0 :=
  left_ne_zero_of_mul (by rw [normalized];exact one_ne_zero :
    phase p q x y * conj (phase p q x y) ≠ 0)

assert_kernel_only zeros
assert_kernel_only flip
assert_kernel_only exchange
assert_kernel_only consecutive
end TetraStereo.Clar.XYZ
