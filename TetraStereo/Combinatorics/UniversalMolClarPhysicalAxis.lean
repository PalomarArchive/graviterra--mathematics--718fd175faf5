module

public import TetraStereo.Combinatorics.UniversalMolClarPhysicalNorm

@[expose] public section

/-! # Normalized X and Z projectors in the laboratory convention

True in the axis mask selects X. True in the output labels
selects the eigenvalue -1, on either X or Z. No stored string
or polynomial convention enters these definitions.
-/
namespace TetraStereo.Clar.Physical
open Finset Inertia Letter Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

def bra (a o : Bool) : Bra :=
  fun x => if a then if o && x then -Dimer.d else Dimer.d else if x = o then 1 else 0

def projector (v : Bra) : Obs Bool := fun x y => conj (v x) * v y

theorem project (a o : Bool) : projector (bra a o) =
    Quantum.scaled (2:ℂ)⁻¹ (eye + Quantum.scaled (Inertia.sign o) (pauli (if a then X else Z))) := by
  funext x y
  cases a <;> cases o <;> cases x <;> cases y <;>
    norm_num [projector,bra,Quantum.scaled,Inertia.sign,pauli,entry,eye,Dimer.d_sq]

theorem complete (a : Bool) : (∑ o, projector (bra a o)) = eye := by
  funext x y
  cases a <;> cases x <;> cases y <;>
    norm_num [projector,bra,eye,Dimer.d_sq]

theorem orthogonal (a s t : Bool) : ∑ x, conj (bra a s x) * bra a t x =
    if s = t then (1:ℂ) else 0 := by
  cases a <;> cases s <;> cases t <;> norm_num [bra,Dimer.d_sq]

variable {I : Type*}

def setting (a z : Bits I) : Row (Sites I) := fun i => bra (a i) (z i)

theorem basis (a : Bits I) : Basis (setting a) :=
  ⟨fun _ _ => rfl,fun i s t => orthogonal (a i) s t⟩

variable [Fintype I]

theorem effect_tens (W : Row (Sites I)) : effect W = tens (fun i => projector (W i)) := by
  funext x y
  simp only [effect,tens,projector,map_prod,prod_mul_distrib]

theorem lab_effect (a z : Bits I) : effect (setting a z) =
    tens (fun i => Quantum.scaled (2:ℂ)⁻¹ (eye +
      Quantum.scaled (Inertia.sign (z i)) (pauli (if a i then X else Z)))) := by
  rw [effect_tens]
  simp only [setting,project]

assert_kernel_only project
assert_kernel_only complete
assert_kernel_only basis
assert_kernel_only lab_effect
end
end TetraStereo.Clar.Physical
