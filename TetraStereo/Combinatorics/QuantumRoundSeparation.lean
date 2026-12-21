module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleUpper
public import TetraStereo.Combinatorics.UniversalMolClarTorusConnected

@[expose] public section

/-! # An exponential separation between two and three measurement rounds -/
namespace TetraStereo.Clar.Hidden.Paper
open Affinity Affinity.Batch Affinity.Triple Quantum
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {n : ℕ} {v w : Bits I → ℂ}

/-- All resources and success inequalities for one specified pair. -/
structure Separation (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) : Prop where
  plus : Target E v
  minus : Target E w
  orthogonal : form v w eye = 0
  rate : 0 < threshold ∧ threshold < 1
  single : ∀ {Z : Type} [Fintype Z] (s : EffectPlan (Sites I) Z), s.Valid →
    variation (batchRecord s v) (batchRecord s w) ≤ threshold ^ n
  cost : ∀ {k x y}, TwoTest v w k x y → 2/3 ≤ success x y →
    threshold⁻¹ ^ n / 3 ≤ x.copies ∧ threshold⁻¹ ^ n / 3 ≤ y.copies ∧
    threshold⁻¹ ^ n / 3 ≤ (k : ℝ)
  readout : ∃ s : Scheme (Sites I) 3, s.Valid ∧ ∃ D,
    (3 + (3/5 : ℝ)^n)/4 ≤ winChance (schemeTable s v) (schemeTable s w) D ∧
    3/4 < winChance (schemeTable s v) (schemeTable s w) D

theorem extract (a : ThreeRound E n v w) : Separation E n v w := by
  obtain ⟨s, hs, _, D, hd⟩ := a.triple
  refine ⟨a.first, a.second, a.orthogonal, ⟨threshold_pos, threshold_lt⟩,
    fun s h => a.batch_effects s h, fun t h => a.toTwoRound.batch_cost t h,
    s, hs, D, hd, lt_of_lt_of_le ?_ hd⟩
  have p : 0 < (3/5 : ℝ)^n := pow_pos (by norm_num) _
  linarith only [p]

theorem explicit_pair {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) :
    Separation E n (l.cat false) (l.cat true) :=
  extract (three_round_layout h pos)

theorem separation (pos : 0 < n) (h : Sextets E n) :
    ∃ v w, Separation E n v w := by
  obtain ⟨v,w,p⟩ := three_round pos h
  exact ⟨v,w,extract p⟩

/-- Apply the cost bound to completeness on the target and soundness on its rival. -/
theorem certification (a : Separation E n v w) {k x y} (t : TwoTest v w k x y)
    (complete : 2/3 ≤ x.accept) (sound : y.accept ≤ 1/3) :
    threshold⁻¹ ^ n / 3 ≤ x.copies ∧ threshold⁻¹ ^ n / 3 ≤ y.copies ∧
    threshold⁻¹ ^ n / 3 ≤ (k : ℝ) := by
  apply a.cost t
  unfold success
  linarith only [complete, sound]

theorem connected_patches (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    (∀ v w, Relation.EqvGen (Support.graph (Torus.edge h)) v w) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Separation (Torus.edge h) (7*h) v w := by
  obtain ⟨solid, size, number, v, w, protocol⟩ := solid_three_round h pos
  exact ⟨solid, Torus.connected, size, number, v, w, extract protocol⟩

/-- The four printed identities in the order 012, 013, 014 and 024.
The upstream proof derives their inputs from the conditional Born equations. -/
theorem certificates (x y : ℝ) :
    (512*x^2+58*x*y+98*y^2)*(80*x*y) +
      (5*x-80*y)*(32*(4*x-y)*(4*x^2+x*y+y^2)) = 2560*(x^2+y^2)^2 ∧
    (564*x^2+254*x*y-914*y^2)*(-8*(3*x^2-22*x*y-13*y^2)) +
      (-251*x+507*y)*(-16*(10*x^3-3*x^2*y-24*x*y^2-15*y^3)) = 26624*(x^2+y^2)^2 ∧
    (830*x^2-98*x*y+2180*y^2)*(-16*(3*x^2-4*x*y-12*y^2)) +
      (-353*x+785*y)*(-32*(5*x^3+6*x^2*y+12*x*y^2+16*y^3)) = 16640*(x^2+y^2)^2 ∧
    (-x^2+2*x*y+3*y^2)*(-32*(x^2+2*x*y+3*y^2)) +
      (2*y)*(32*y*(3*x^2+6*x*y+5*y^2)) = 32*(x^2+y^2)^2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

assert_kernel_only extract
assert_kernel_only explicit_pair
assert_kernel_only separation
assert_kernel_only certification
assert_kernel_only connected_patches
assert_kernel_only certificates

end
end TetraStereo.Clar.Hidden.Paper
