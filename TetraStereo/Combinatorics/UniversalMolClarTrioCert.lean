module

public import TetraStereo.Combinatorics.UniversalMolClarFourLocal

@[expose] public section

/-! # Three physical bases at a honeycomb corner

The three slopes are 0, 1, and 1+i. If the two spectator bits agree
the four rows suffice. Otherwise a vanishing coefficient in one of
the first three columns supplies the missing fourth equation.
-/
namespace TetraStereo.Clar.Trio
open Four
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Axis := Fin 3
def next (p : Axis) : Axis := p + 1
def tip (p : Axis) := next (next p)
def slope (p : Axis) : G := if p = 0 then (0,0) else if p = 1 then (1,0) else (1,1)
def spin (p : Axis) := cell (slope p)

/-- The left spin comes first in the oriented singlet.
Same-color pairs cannot be edges. Assign a nonzero dummy on them. -/
def bond (p q : Axis) (x y : Bool) : G :=
  if p = q then (1,0) else
    gm (spin q y false) (spin p x true) - gm (spin q y true) (spin p x false)

def num (p : Axis) (i : Fin 4) := bond p (tip p) (first i) (second i)
def den (p : Axis) (a u : Bool) (i : Fin 4) :=
  gm (bond p (next p) (first i) a) (bond (next p) (tip p) u (second i))

def block (p : Axis) (a u : Bool) : Box := fun i j =>
  gm (if first j then num p i else den p a u i) (gs (if second j then num p i else den p a u i))

def repair (p : Axis) (a u : Bool) (k : Fin 3) : Box := fun i j =>
  if a = u ∨ i ≠ 3 then block p a u i j else if j = k.castSucc then (1,0) else 0

theorem edges : ∀ p q a b, bond p q a b ≠ 0 := by decide +kernel

theorem certificate : ∀ p a u k, determinant (repair p a u k) ≠ 0 := by decide +kernel

theorem deficiency : ∀ p a, determinant (block p a (!a)) = 0 := by decide +kernel

assert_kernel_only edges
assert_kernel_only certificate
assert_kernel_only deficiency
end TetraStereo.Clar.Trio
