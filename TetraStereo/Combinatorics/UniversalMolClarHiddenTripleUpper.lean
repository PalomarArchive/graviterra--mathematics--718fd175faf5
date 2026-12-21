module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleDecision
public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchLower

@[expose] public section

/-! # One copy with three parallel rounds versus exponentially many with two -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- One fixed orthogonal pair with both the two-round lower bound and a
single-copy three-round test. All the earlier static bounds apply too. -/
structure ThreeRound (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) :
    Prop extends TwoRound E n v w where
  triple : ∃ s : Scheme (Sites I) 3, s.Valid ∧
    (1+(3/5:ℝ)^n)/2 ≤ variation (schemeTable s v) (schemeTable s w) ∧
    ∃ D, (3+(3/5:ℝ)^n)/4 ≤ winChance (schemeTable s v) (schemeTable s w) D

theorem three_round_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : ThreeRound E n (l.cat false) (l.cat true) :=
  ⟨two_round_layout h pos,l.simultaneous Triple.readout,l.simultaneous_valid readout_valid,
    l.triple_visibility,l.simultaneous_chance pos third_data⟩

theorem three_round (pos : 0 < n) (h : Sextets E n) : ∃ v w, ThreeRound E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,three_round_layout e pos⟩

theorem three_round_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, ThreeRound E n v w :=
  three_round pos h.1

theorem solid_three_round (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, ThreeRound (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    three_round_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only three_round
assert_kernel_only three_round_clar
assert_kernel_only solid_three_round

end
end TetraStereo.Clar.Hidden
