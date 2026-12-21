module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenIndependent

@[expose] public section

/-! # A binomial overlap controls every adaptive choice of Pauli setting -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

def pairLoss (x y : ℂ) :=
  (Real.sqrt (Complex.normSq (Quantum.Dimer.d * (x+y))) -
   Real.sqrt (Complex.normSq (Quantum.Dimer.d * (x-y)))) ^ 2

theorem pair_upper (x y : ℂ) :
    pairLoss x y ≤ 2 * min (Complex.normSq x) (Complex.normSq y) := by
  have a := sqrt_gap x y
  have b := sqrt_gap y x
  rw [add_comm y x,show y-x = -(x-y) by ring,mul_neg,Complex.normSq_neg] at b
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min a b

omit [Fintype J] in
theorem Layout.loss_sum (F : Sites I → Bool → Bra) :
    rootLoss (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) =
      ∑ z, pairLoss (observed F (l.branch false) z) (observed F (l.branch true) z) := by
  rw [seen_row,seen_row,rootLoss]
  simp only [table,l.interference,phase,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,←sub_eq_add_neg,pairLoss]

theorem Layout.branch_probability (f : ∀ i, Frame (F i)) (b : Bool) :
    Distribution (table F (l.branch b)) := by
  refine ⟨fun _ => Complex.normSq_nonneg _,?_⟩
  simp only [table,Complex.normSq_eq_norm_sq,l.branch_dist f]

theorem Layout.mass_bound (f : ∀ i, Frame (F i))
    (s : ∀ k, Separated r (law (l.front F k) false) (law (l.front F k) true)) :
    rootLoss (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) ≤
      2 * branchMass r n := by
  have g := (l.compress f s).tv
  rw [l.loss_sum]
  apply le_trans (sum_le_sum fun z _ => pair_upper _ _)
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change (∑ z, min (table F (l.branch false) z) (table F (l.branch true) z)) ≤ _
  rw [overlap_mass (l.branch_probability f false) (l.branch_probability f true),branchMass,
    overlap_mass (trial_dist r false n) (trial_dist r true n)]
  exact sub_le_sub_left g _

theorem Layout.permitted {E : I → I → Prop} {W : Bits I → Product.Row (Sites I)}
    (p : Permit E (paletteMode r) W) :
    rootLoss (seen W (l.cat false)) (seen W (l.cat true)) ≤ 2*branchMass r n := by
  cases r with
  | false =>
    cases p with
    | xyz C =>
      exact l.mass_bound (fun i => (rows_unit (shell_basis C) i).1)
        (fun k => separated_xyz (l.head_palette (palette_xyz C) k) (l.indexed C k))
  | true =>
    cases p with
    | binary a =>
      refine l.mass_bound (fun i => (rows_unit (Physical.basis a) i).1)
        (fun k => separated_xz (l.head_palette (palette_physical a) k) ?_
          (fun i => physical_real a (l.sites (.inl (k,i)))))
      intro i
      rw [l.head_eq]
      unfold colorOf
      split <;> decide

assert_kernel_only Layout.permitted

end
end TetraStereo.Clar.Hidden
