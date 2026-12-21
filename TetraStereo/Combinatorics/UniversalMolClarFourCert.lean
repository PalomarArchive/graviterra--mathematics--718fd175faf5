module

public import TetraStereo.Combinatorics.UniversalMolClarFourInteger

@[expose] public section

/-! # Sixteen local inversions in exact arithmetic

The two right axes have slopes 0 and 1. The two left axes have
slopes 1+i and 1-i. Within each basis, row 1 is orthogonal to row 0.
The matrix clears all denominators of the corner ratio.
-/
namespace TetraStereo.Clar.Four
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def first (k : Fin 4) : Bool := k.val % 2 == 1
def second (k : Fin 4) : Bool := 2 ≤ k.val
def index (a b : Bool) : Fin 4 :=
  if b then (if a then 3 else 2) else (if a then 1 else 0)

@[simp] theorem fst (a b : Bool) : first (index a b) = a := by cases a <;> cases b <;> rfl
@[simp] theorem snd (a b : Bool) : second (index a b) = b := by cases a <;> cases b <;> rfl

def rSlope (p : Bool) : G := if p then (1,0) else (0,0)
def lSlope (p : Bool) : G := if p then (1,-1) else (1,1)

def cell (s : G) (z i : Bool) : G :=
  if z then (if i then (1,0) else -gs s) else (if i then s else (1,0))

def link (p q x y : Bool) : G :=
  gm (cell (rSlope p) x false) (cell (lSlope q) y false) +
    gm (cell (rSlope p) x true) (cell (lSlope q) y true)

def num (p q : Bool) (i : Fin 4) :=
  link p (!q) (first i) (second i)

def den (p q a u : Bool) (i : Fin 4) :=
  gm (link p q (first i) a) (link (!p) (!q) u (second i))

def localBox (p q a u : Bool) : Box :=
  fun i j => gm (if first j then num p q i else den p q a u i)
    (gs (if second j then num p q i else den p q a u i))

theorem links : ∀ p q a b, link p q a b ≠ 0 := by decide +kernel

def expected (p q a u : Bool) : ℤ :=
  let d : ℤ := if p then (if a == u then 1008 else -144)
    else (if a == u then -36 else -180)
  if a == q then d else -d

theorem certificates : ∀ p q a u,
    determinant (localBox p q a u) = (0,expected p q a u) := by decide +kernel

theorem certified (p q a u : Bool) : determinant (localBox p q a u) ≠ 0 := by
  rw [certificates]
  exact (show ∀ p q a u, ((0,expected p q a u) : G) ≠ 0 by decide +kernel) p q a u

assert_kernel_only links
assert_kernel_only certificates
assert_kernel_only certified
end TetraStereo.Clar.Four
