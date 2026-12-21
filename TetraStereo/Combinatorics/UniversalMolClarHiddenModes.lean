module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenAffinity
public import TetraStereo.Combinatorics.UniversalMolClarHiddenTheorem

@[expose] public section

/-! # Three Pauli settings classes, including the fixed readout masks -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop}

inductive Mode
  | xyz
  | binary
  | potential

def shell (C : Sites I → Tri) := row (fun i => XYZ.gate (C i))

/-- Each case is an actual normalized basis in laboratory coordinates. -/
inductive Permit (E : I → I → Prop) : Mode → (Bits I → Product.Row (Sites I)) → Prop
  | xyz (C : Sites I → Tri) : Permit E .xyz (shell C)
  | binary (a : Bits I) : Permit E .binary (Physical.setting a)
  | pXYZ (C : Sites I → Tri) (p : Potential E C) : Permit E .potential (shell C)
  | pBinary (a : Bits I) (p : Potential E fun i => colorOf (a i)) :
      Permit E .potential (Physical.setting a)

def rate : Mode → ℝ
  | .xyz => xyzBase
  | .binary => binaryBase false
  | .potential => binaryBase true

theorem rate_pos (m : Mode) : 0 < rate m := by
  cases m
  · exact lt_of_lt_of_le (by norm_num) xyz_floor
  · exact binary_pos false
  exact binary_pos true

theorem rate_lt (m : Mode) : rate m < 1 := by
  cases m
  · exact xyz_top
  · exact binary_lt false
  exact binary_lt true

theorem shell_basis (C : Sites I → Tri) : Product.Basis (shell C) :=
  ⟨fun _ _ => rfl,fun i => XYZ.orthogonal (C i)⟩

variable {m : Mode} {W : Bits I → Product.Row (Sites I)}

theorem Permit.basis (p : Permit E m W) : Product.Basis W := by
  cases p with
  | xyz C | pXYZ C _ => exact shell_basis C
  | binary a | pBinary a _ => exact Physical.basis a

theorem stripe (c : Chart E) : Permit E .potential (XYZ.setting c) :=
  .pXYZ _ (painted c)

theorem constant_right (a : Bits I) (h : sameRight a) :
    Permit E .potential (Physical.setting a) := .pBinary a (right_potential a h)

variable [Fintype I] [Fintype J] {l : Layout I J n}

theorem Layout.mode_tv (v : l.Valid E) (p : Permit E m W) :
    variation (seen W (l.cat false)) (seen W (l.cat true)) ≤ rate m ^ n := by
  cases p with
  | xyz C => exact l.xyz C
  | binary a => exact l.binary a false (by simp)
  | pXYZ C h =>
    exact l.compare_tv (fun i => (rows_unit (shell_basis C) i).1) (l.xyz_dom v h)
  | pBinary a h =>
    exact l.compare_tv (fun i => (rows_unit (Physical.basis a) i).1) (l.xz_dom v h)

theorem Layout.mode_root (v : l.Valid E) (p : Permit E .potential W) :
    rootLoss (seen W (l.cat false)) (seen W (l.cat true)) ≤ 2 * (3/5:ℝ)^n := by
  cases p with
  | pXYZ C h => exact l.roots (fun i => (rows_unit (shell_basis C) i).1) (l.xyz_dom v h)
  | pBinary a h => exact l.roots (fun i => (rows_unit (Physical.basis a) i).1) (l.xz_dom v h)

assert_kernel_only stripe
assert_kernel_only Layout.mode_tv
assert_kernel_only Layout.mode_root

end
end TetraStereo.Clar.Hidden
