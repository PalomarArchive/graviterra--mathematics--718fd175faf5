module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenAxis
public import TetraStereo.Combinatorics.UniversalMolClarXYZGate
public import TetraStereo.Combinatorics.UniversalMolClarPhysicalAxis

@[expose] public section

/-! # The physical Pauli bases in the block coordinates -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

private theorem inverse_two : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2:ℝ)⁻¹ := by
  rw [←mul_inv,Real.mul_self_sqrt (by norm_num)]

def colorOf (a : Bool) : Tri := if a then 1 else 0

theorem physical_axis (a z : Bool) : OnAxis (Physical.bra a z) (colorOf a) := by
  cases a <;> cases z <;> norm_num [OnAxis,direction,raw,weight,pole,Affinity.flip,colorOf,
    Physical.bra,Complex.normSq_apply,Quantum.Dimer.d,←Complex.ofReal_inv,inverse_two]

theorem xyz_axis (c : Tri) (z : Bool) : OnAxis (XYZ.gate c z) c := by
  fin_cases c <;> cases z <;> norm_num [OnAxis,direction,raw,weight,pole,Affinity.flip,
    XYZ.gate,XYZ.raw,XYZ.uniform,XYZ.spin,XYZ.slope,Four.scaleAt,Four.square,
    Four.embed,Four.cell,Four.gs,Complex.normSq_apply,inverse_two] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

variable {I : Type*}

theorem palette_physical (a : Bits I) :
    Palette (gauge fun i => Physical.bra (a i)) (fun i => colorOf (a i)) :=
  gauge_palette ⟨fun i => (rows_unit (Physical.basis a) i).1,fun i => physical_axis (a i)⟩

theorem palette_xyz (C : Sites I → Tri) :
    Palette (gauge fun i => XYZ.gate (C i)) C := by
  have u : Product.Basis (row fun i => XYZ.gate (C i)) :=
    ⟨fun _ _ => rfl,fun i => XYZ.orthogonal (C i)⟩
  exact gauge_palette ⟨fun i => (rows_unit u i).1,fun i => xyz_axis (C i)⟩

theorem physical_real (a : Bits I) (i : Sites I) (z b : Bool) :
    conj (gauge (fun j => Physical.bra (a j)) i z b) =
      gauge (fun j => Physical.bra (a j)) i z b := by
  cases i <;> cases z <;> cases b <;> simp [gauge,Physical.bra,apply_ite (starRingEnd ℂ)]

assert_kernel_only palette_physical
assert_kernel_only palette_xyz

end
end TetraStereo.Clar.Hidden
