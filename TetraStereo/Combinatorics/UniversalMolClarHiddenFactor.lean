module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenStates
public import TetraStereo.Combinatorics.UniversalMolClarHiddenGauge

@[expose] public section

/-! # Factoring a measured global singlet amplitude into hexagon and dimer factors -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  (F : Sites I → Z → Bra)

theorem Layout.amplitude (s : Fin n → Bool) (z : Sites I → Z) :
    Product.amplitude (row F z) (l.drawing s) =
      (∏ k, term ((l.groups F).1 k) (s k) ((l.groups z).1 k)) *
      (∏ j, link ((l.groups F).2 j true ((l.groups z).2 j true))
        ((l.groups F).2 j false ((l.groups z).2 j false))) := by
  rw [Product.amplitude,←Equiv.prod_comp l.R,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Layout.face,Layout.tail,term_links]
  rfl

theorem Layout.bond (s : Fin n → Bool) (z : Sites I → Z) :
    observed (gauge F) (Bonds.bond (l.drawing s)) z =
      (∏ k, Dimer.d ^ 3 * term ((l.groups F).1 k) (s k) ((l.groups z).1 k)) *
      (∏ j, residue ((l.groups F).2 j) ((l.groups z).2 j)) := by
  rw [observed_bond,l.amplitude,l.size]
  simp only [residue,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_add,←pow_mul,
    Nat.mul_comm 3]
  ring

theorem Layout.paid (s : Fin n → Bool) (z : Sites I → Z) (b : Bool) :
    multiplier b s * observed (gauge F) (Bonds.bond (l.drawing s)) z =
      (∏ k, coefficient b (s k) * term ((l.groups F).1 k) (s k) ((l.groups z).1 k)) *
      (∏ j, residue ((l.groups F).2 j) ((l.groups z).2 j)) := by
  rw [l.bond,multiplier,←mul_assoc,←prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ Dimer.d_ne)]

theorem Layout.factor (z : Sites I → Z) (b : Bool) :
    observed (gauge F) (l.branch b) z =
      (∏ k, block ((l.groups F).1 k) b ((l.groups z).1 k)) *
      (∏ j, residue ((l.groups F).2 j) ((l.groups z).2 j)) := by
  have e : observed (gauge F) (l.branch b) z =
      ∑ s, multiplier b s * observed (gauge F) (Bonds.bond (l.drawing s)) z := by
    simp only [observed,branch,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [e]
  simp only [l.paid,expansion,Fintype.prod_sum,sum_mul]

assert_kernel_only Layout.factor

end
end TetraStereo.Clar.Hidden
