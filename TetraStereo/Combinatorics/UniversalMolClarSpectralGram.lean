module

public import TetraStereo.Combinatorics.UniversalMolClarRanks
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-! # Standard density matrices associated with Clar ensembles

The original entrywise pairing uses the transpose of the usual
density matrix. Here we use the usual order of indices throughout,
so that an expectation is a trace and a positive state is a
self-product with a conjugate transpose.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H L : Type*} {i j : ℕ}

def amplitude (A : Ens H i) : Matrix H (Fin i) ℂ := Matrix.of A

def density (A : Ens H i) : Matrix H H ℂ := Matrix.of fun x y => gram A y x

theorem density_apply (A : Ens H i) (x y : H) : density A x y = gram A y x := rfl

theorem density_mul (A : Ens H i) : density A = amplitude A * (amplitude A)ᴴ := by
  ext x y
  simp only [density_apply, gram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    amplitude, Matrix.of_apply, starRingEnd_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem density_eq_iff {A : Ens H i} {B : Ens H j} :
    density A = density B ↔ gram A = gram B := by
  constructor
  · intro h
    funext x y
    exact Matrix.ext_iff.mpr h y x
  intro h
  ext x y
  rw [density_apply,density_apply,h]

theorem density_pos [Fintype H] (A : Ens H i) : (density A).PosSemidef := by
  rw [density_mul]
  exact Matrix.posSemidef_self_mul_conjTranspose _

variable [Fintype H]

theorem density_rank (A : Ens H i) : (density A).rank = (amplitude A).rank := by
  rw [density_mul, Matrix.rank_self_mul_conjTranspose]

theorem gram_rank (A : Ens H i) : (Matrix.of (gram A)).rank = (density A).rank :=
  Matrix.rank_transpose (density A)

theorem density_rank_le (A : Ens H i) : (density A).rank ≤ i := by
  rw [density_rank]
  simpa using Matrix.rank_le_card_width (amplitude A)

theorem read_trace (A : Ens H i) (O : Obs H) :
    read A O = (density A * Matrix.of O).trace := by
  rw [read,pair,sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,density_apply,Matrix.of_apply]

theorem read_eye_trace (A : Ens H i) : read A eye = (density A).trace := by
  simp [read,pair,eye,Matrix.trace,density_apply]

def State (M : Matrix H H ℂ) := M.PosSemidef ∧ M.trace = 1

theorem state_iff (A : Ens H i) : State (density A) ↔ read A eye = 1 := by
  rw [State,read_eye_trace,and_iff_right (density_pos A)]

assert_kernel_only density_mul
assert_kernel_only density_eq_iff
assert_kernel_only density_rank
assert_kernel_only gram_rank
assert_kernel_only read_trace
assert_kernel_only state_iff
end
end TetraStereo.Clar.Quantum.Spectral
