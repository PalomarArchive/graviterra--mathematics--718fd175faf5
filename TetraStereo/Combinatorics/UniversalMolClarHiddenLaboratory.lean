module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenVariation

@[expose] public section

/-! # The laboratory probability table for each product basis -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Z → Bra}

def seen (W : Bits I → Product.Row (Sites I)) (v : Bits I → ℂ) (z : Bits I) : ℝ :=
  (Quantum.read (Quantum.vector v) (Product.effect (W z))).re

theorem seen_eq {W : Bits I → Product.Row (Sites I)} (h : Product.Basis W)
    (v : Bits I → ℂ) : seen W v = table (rows W) v := by
  funext z
  simp [seen,Product.read_effect,table,observed_dot,rows_row h]
  rfl

omit [Fintype I] in
theorem gauge_rows {W : Bits I → Product.Row (Sites I)} :
    rows (fun z => Product.lab (W z)) = gauge (rows W) := by
  funext i z b
  cases i <;> cases b <;> simp [Product.lab,rows,gauge]

theorem Layout.projective {W : Bits I → Product.Row (Sites I)} (h : Product.Basis W) :
    variation (seen W (l.cat false)) (seen W (l.cat true)) ≤ (1 - 8/2475:ℝ)^n := by
  have u := rows_unit h.lab
  have m := l.variation_bound (fun i => (u i).1) true (fun _ i => (u i).2)
  simpa only [seen_eq h,gauge_rows,gauge_gauge,base,ite_true] using m

def Distribution {K : Type*} [Fintype K] (P : K → ℝ) : Prop :=
  (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1

theorem table_dist (f : ∀ i, Frame (F i)) {v : Bits I → ℂ}
    (h : Quantum.energy (Quantum.vector v) = 1) : Distribution (table F v) := by
  refine ⟨fun z => Complex.normSq_nonneg _,?_⟩
  apply Complex.ofReal_injective
  have u := congrArg Complex.ofReal h
  simp only [Quantum.energy,Quantum.vector,Fintype.sum_unique,Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self] at u
  simpa only [table,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,parseval f] using u

theorem seen_dist {W : Bits I → Product.Row (Sites I)} (h : Product.Basis W)
    {v : Bits I → ℂ} (e : Quantum.energy (Quantum.vector v) = 1) :
    Distribution (seen W v) := by
  rw [seen_eq h]
  exact table_dist (fun i => (rows_unit h i).1) e

assert_kernel_only Layout.projective
assert_kernel_only seen_dist

end
end TetraStereo.Clar.Hidden
