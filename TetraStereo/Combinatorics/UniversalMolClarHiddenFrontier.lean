module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCoinCost
public import TetraStereo.Combinatorics.UniversalMolClarHiddenVisible

@[expose] public section

/-! # One pair with tight single-copy and finite-sample Pauli rates -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)} {r : Bool}

/-- Simultaneous attainment of exponential rates for total variation and copy cost,
on the same setting in each alphabet. -/
structure Frontier (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ)
    : Prop extends Sharp E n v w where
  binary : ∃ W, Permit E .binary W ∧
    variation (seen W v) (seen W w) = rate .binary ^ n ∧
    rootLoss (seen W v) (seen W w) = 2 * branchMass true n
  xyz : ∃ W, Permit E .xyz W ∧
    rate .xyz ^ n ≤ 2 * variation (seen W v) (seen W w) ∧
    branchMass false n ≤ 2 * rootLoss (seen W v) (seen W w)

theorem frontier_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Frontier E n (l.cat false) (l.cat true) := by
  have x (i) : Frame (Physical.bra (l.twoPaint i)) := (rows_unit (Physical.basis l.twoPaint) i).1
  have y (i) : Frame (XYZ.gate (l.threePaint i)) := (rows_unit (shell_basis l.threePaint) i).1
  exact ⟨sharp_layout h pos,
    ⟨Physical.setting l.twoPaint,.binary _, l.binary_rate x l.two_hinges,l.exact_binary x l.two_hinges⟩,
    ⟨shell l.threePaint,.xyz _, l.visible_rate y l.three_hinges,l.efficiency y l.three_hinges⟩⟩

theorem frontier (pos : 0 < n) (h : Sextets E n) : ∃ v w, Frontier E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,frontier_layout e pos⟩

theorem frontier_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Frontier E n v w :=
  frontier pos h.1

theorem solid_frontier (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Frontier (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    frontier_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

/-- No potential setting, including all-Z, simulates every binary mask. -/
theorem Frontier.outside (e : Frontier E n v w) :
    ∃ W, Permit E .binary W ∧ ∀ D, Permit E .potential D →
      variation (seen D v) (seen D w) < variation (seen W v) (seen W w) ∧
      ¬ Garble (seen D v) (seen D w) (seen W v) (seen W w) := by
  obtain ⟨W,p,u,_⟩ := e.binary
  refine ⟨W,p,fun D d => ?_⟩
  have f : rate .potential < rate .binary := by
    change binaryBase true < binaryBase false
    simp only [binaryBase,ite_true,Bool.false_eq_true,ite_false]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have a := (e.total d).trans_lt (pow_lt_pow_left₀ f (rate_pos _).le e.positive.ne')
  rw [←u] at a
  exact ⟨a,fun h => a.not_ge h.tv⟩

assert_kernel_only frontier
assert_kernel_only frontier_clar
assert_kernel_only solid_frontier
assert_kernel_only Frontier.outside

end
end TetraStereo.Clar.Hidden
