module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTerms

@[expose] public section

/-! # Parseval for finite product spin measurements -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z] {F : V → Z → Bra}

def basisAmp (F : V → Z → Bra) (x : V → Bool) (z : V → Z) : ℂ :=
  ∏ i, F i (z i) (x i)

theorem basis_orthogonal (f : ∀ i, Frame (F i)) (x y : V → Bool) :
    ∑ z, conj (basisAmp F x z) * basisAmp F y z = if x = y then 1 else 0 := by
  have e (i) := f i (x i) (y i)
  simp only [basisAmp,map_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i w => conj (F i w (x i)) * F i w (y i))]
  simp only [e]
  by_cases h : x = y
  · subst y; simp
  rw [ite_eq_right h]
  obtain ⟨i,n⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right n)

def observed (F : V → Z → Bra) (v : (V → Bool) → ℂ) (z : V → Z) : ℂ :=
  ∑ x, basisAmp F x z * v x

theorem parseval (f : ∀ i, Frame (F i)) (v w : (V → Bool) → ℂ) :
    ∑ z, conj (observed F v z) * observed F w z = ∑ x, conj (v x) * w x := by
  have e (x y : V → Bool) :
      (∑ z, conj (basisAmp F x z * v x) * (basisAmp F y z * w y)) =
        (if x = y then 1 else 0) * (conj (v x) * w y) := by
    rw [←basis_orthogonal f x y,sum_mul]
    exact sum_congr rfl fun z _ => by rw [map_mul];ring
  simp only [observed,map_sum,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [e]
  simp

def residue (A : Bool → Z → Bra) (z : Bool → Z) :=
  Dimer.d * link (A true (z true)) (A false (z false))

theorem residue_unit {A : Bool → Z → Bra} (a : ∀ i, Frame (A i)) :
    ∑ z, conj (residue A z) * residue A z = 1 := by
  let U := basisAmp A (fun _ => false)
  let W := basisAmp A (fun _ => true)
  have e (z : Bool → Z) : conj (residue A z) * residue A z =
      (2:ℂ)⁻¹ * ((conj (U z) * U z + conj (W z) * W z) +
        (conj (U z) * W z + conj (W z) * U z)) := by
    rw [←Dimer.d_sq]
    simp [U,W,residue,link,basisAmp]
    ring
  have ne : (fun _ : Bool => false) ≠ (fun _ => true) := by decide
  simp only [e,←mul_sum,sum_add_distrib,U,W]
  rw [basis_orthogonal a,basis_orthogonal a,basis_orthogonal a,basis_orthogonal a]
  norm_num [ne,Ne.symm ne]

assert_kernel_only parseval
assert_kernel_only residue_unit

end
end TetraStereo.Clar.Hidden
