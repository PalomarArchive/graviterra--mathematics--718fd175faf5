module

public import TetraStereo.Combinatorics.UniversalMolClarProductBond

@[expose] public section

/-! # Physical singlet overlaps are determinants of two bra rows -/
namespace TetraStereo.Clar.Product
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]

abbrev Bra := Bool → ℂ
def wedge (a b : Bra) := a false * b true - a true * b false

theorem antisymmetric (W : Row (Sites I)) (P : Equiv.Perm I) :
    dot W (Bonds.bond P) =
      Dimer.d ^ Fintype.card I * ∏ i, wedge (W (.inl (P i))) (W (.inr i)) := by
  rw [←lab_lab W,lab_bond,lab_lab,amplitude]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [lab,wedge]
  ring

assert_kernel_only antisymmetric
end
end TetraStereo.Clar.Product
