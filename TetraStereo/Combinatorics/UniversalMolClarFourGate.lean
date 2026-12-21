module

public import TetraStereo.Combinatorics.UniversalMolClarFourIndependent
public import TetraStereo.Combinatorics.UniversalMolClarProductBond

@[expose] public section

/-! # A single fixed arrangement of four physical spin axes

The local matrices below are the stored bras. In these coordinates
their first rows are (1,0), (1,1), (1,1+i), (1,1-i), after division
by their norms. The function lab puts them on the physical spins.
-/
namespace TetraStereo.Clar.Four
open Finset Product
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def direction (l color : Bool) : G := if l then lSlope color else rSlope color
def square (l color : Bool) : ℤ := if l then 3 else if color then 2 else 1
def scaleAt (l color : Bool) : ℂ := ((Real.sqrt (square l color))⁻¹ : ℝ)

theorem gauss :
    ∀ l t x y : Bool,
      (gm (gs (cell (direction l t) x true)) (cell (direction l t) y true) +
      gm (gs (cell (direction l t) x false)) (cell (direction l t) y false)) =
      (if x = y then (square l t,0) else 0) := by decide +kernel

theorem pos (l t : Bool) : (0 : ℝ) < square l t := by
  cases l <;> cases t <;> norm_num [square]

theorem scale_ne (l t : Bool) : scaleAt l t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (pos l t)).ne')

theorem normal (l t : Bool) :
    conj (scaleAt l t) * scaleAt l t * embed (square l t,0) = 1 := by
  have u : embed (square l t,0) = ((square l t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [embed]
  rw [u,scaleAt,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_mul,←mul_inv,
    Real.mul_self_sqrt (pos _ _).le,inv_mul_cancel₀ (pos _ _).ne',Complex.ofReal_one]

def gate (l t x b : Bool) : ℂ :=
  scaleAt l t * embed (cell (direction l t) x b)

theorem orthogonal (l t x y : Bool) : ∑ b, conj (gate l t x b) * gate l t y b =
    if x = y then 1 else 0 := by
  have s := congrArg embed (gauss l t x y)
  rw [add,mul,mul,adj,adj] at s
  rw [Fintype.sum_bool]
  unfold gate
  rw [map_mul,map_mul,mul_mul_mul_comm (conj (scaleAt l t)),mul_mul_mul_comm
    (conj (scaleAt l t)) (conj (embed (cell _ x false))),←mul_add,s]
  split
  · exact normal _ _
  have e : embed 0 = 0 := by apply Complex.ext <;> simp [embed]
  rw [e,mul_zero]

def side : Sites I → Bool := Sum.elim (fun _ => true) (fun _ => false)
def color (c : Chart E) : Sites I → Bool := Sum.elim (left c) (right c)
def unit (c : Chart E) (i : Sites I) := scaleAt (side i) (color c i)
def unscaled (c : Chart E) (z : Bits I) : Row (Sites I) :=
  fun i b => embed (cell (direction (side i) (color c i)) (z i) b)
def setting (c : Chart E) (z : Bits I) := lab (multiply (unit c) (unscaled c z))

theorem physical_basis (c : Chart E) : Basis (setting c) :=
  Basis.lab (W := fun z => multiply (unit c) (unscaled c z))
    ⟨fun _ _ => rfl,fun i x y => orthogonal (side i) (color c i) x y⟩

variable [Fintype I]

omit [Fintype I] in
theorem local_link (c : Chart E) (z : Bits I) (i j : I) :
    ∑ b, unscaled c z (.inr i) b * unscaled c z (.inl j) b = edge c z i j := by
  rw [Fintype.sum_bool,add_comm,edge,link,add,mul,mul]
  rfl

theorem bond_outcome (c : Chart E) (z : Bits I) (P : Equiv.Perm I) :
    dot (setting c z) (Bonds.bond P) =
      ((∏ i, unit c i) * Quantum.Dimer.d ^ Fintype.card I) * Oblique.pattern (edge c z) P := by
  rw [setting,lab_dot,scaled,←lab_dot,lab_bond,mul_assoc]
  simp only [amplitude,local_link,Oblique.pattern]

assert_kernel_only physical_basis
assert_kernel_only bond_outcome
end
end TetraStereo.Clar.Four
