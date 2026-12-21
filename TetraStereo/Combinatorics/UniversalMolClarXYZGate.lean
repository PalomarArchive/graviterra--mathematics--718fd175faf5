module

public import TetraStereo.Combinatorics.UniversalMolClarXYZIndependent
public import TetraStereo.Combinatorics.UniversalMolClarFourGate
public import TetraStereo.Combinatorics.UniversalMolClarProductWedge

@[expose] public section

/-! # A single fixed Pauli setting on the physical spins

Right sites read y−x modulo three, left sites y−x−1, with residues
0, 1 and 2 for Z, X and Y. The first Y bra has eigenvalue −1.
-/
namespace TetraStereo.Clar.XYZ
open Finset Matching Product
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def shade (c : Chart E) : Sites I → Axis := Sum.elim (left c) (right c)
def uniform (p : Axis) := Four.scaleAt false (p != 0)
def raw (p : Axis) (x b : Bool) := Four.embed (spin p x b)
def gate (p : Axis) (x b : Bool) := uniform p * raw p x b

theorem gauss :
    ∀ p x y,
      (Four.gm (Four.gs (spin p x true)) (spin p y true) +
      Four.gm (Four.gs (spin p x false)) (spin p y false)) =
      (if x = y then (Four.square false (p != 0),0) else 0) := by decide +kernel

theorem orthogonal (p : Axis) (x y : Bool) :
    ∑ b, conj (gate p x b) * gate p y b = if x = y then 1 else 0 := by
  have s := congrArg Four.embed (gauss p x y)
  rw [Four.add,Four.mul,Four.mul,Four.adj,Four.adj] at s
  rw [Fintype.sum_bool]
  unfold gate raw
  rw [map_mul,map_mul,mul_mul_mul_comm (conj (uniform p)),mul_mul_mul_comm
    (conj (uniform p)) (conj (Four.embed (spin _ x false))),←mul_add,s]
  split
  · exact Four.normal _ _
  rw [zero,mul_zero]

def setting (c : Chart E) (z : Bits I) : Row (Sites I) :=
  fun i => gate (shade c i) (z i)

theorem physical_basis (c : Chart E) : Basis (setting c) :=
  ⟨fun _ _ => rfl,fun i => orthogonal (shade c i)⟩

def unscaled (c : Chart E) (z : Bits I) : Row (Sites I) :=
  fun i => raw (shade c i) (z i)

theorem local_link (c : Chart E) (z : Bits I) (i j : I) :
    wedge (unscaled c z (.inl j)) (unscaled c z (.inr i)) = edge c z i j := by
  rw [edge,bond,Four.sub,Four.mul,Four.mul]
  rfl

variable [Fintype I]
def prefactor (c : Chart E) := (∏ i, uniform (shade c i)) * Quantum.Dimer.d ^ Fintype.card I

theorem prefactor_ne (c : Chart E) : prefactor c ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Four.scale_ne _ _) (pow_ne_zero _ Quantum.Dimer.d_ne)

theorem bond_outcome (c : Chart E) (z : Bits I) (P : Drawing E) :
    dot (setting c z) (Bonds.bond P.val) =
      prefactor c * Oblique.pattern (edge c z) P.val := by
  change dot (multiply (fun i => uniform (shade c i)) (unscaled c z)) _ = _
  rw [scaled,antisymmetric,prefactor,Oblique.pattern,mul_assoc]
  exact congrArg ((∏ i, uniform (shade c i)) * ·) (congrArg (Quantum.Dimer.d ^ Fintype.card I * ·)
    (prod_congr rfl fun i _ => local_link c z i _))

assert_kernel_only physical_basis
assert_kernel_only bond_outcome
end
end TetraStereo.Clar.XYZ
