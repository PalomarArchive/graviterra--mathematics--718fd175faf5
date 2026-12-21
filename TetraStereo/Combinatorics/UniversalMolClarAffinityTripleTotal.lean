module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleLeaves

@[expose] public section

/-! # Enumerating histories without retaining measurement settings as extra data -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool

def pack : Six ≃ (Site → Bool) where
  toFun := fun (i,j,k,l,r,t) => leaf ⟨i,j,k,l⟩ r t
  invFun z := (z s₀,z s₂,z s₁,z s₄,z s₅,z s₃)
  left_inv _ := rfl
  right_inv := leaf_history

theorem layers {M : Type*} [AddCommMonoid M] (f : (Site → Bool) → M) :
    (∑ z, f z) = ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ t, f (leaf ⟨i,j,k,l⟩ r t) := by
  rw [←Equiv.sum_comp pack]
  simp only [Six,Fintype.sum_prod_type]
  rfl

theorem amp_total (b : Bool) : (∑ z, Complex.normSq (amp b z)) = 1 := by
  rw [layers]
  simp only [amp_leaf,Prefix.prob,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,
    ←mul_sum,Prefix.P_total]
  norm_num

assert_kernel_only layers
assert_kernel_only amp_total

end
end TetraStereo.Clar.Affinity.Triple
