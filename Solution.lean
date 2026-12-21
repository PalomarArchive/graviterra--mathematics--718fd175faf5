module

public import TetraStereo.Combinatorics.QuantumRoundSeparation

@[expose] public section

/-!
# Two versus three rounds of single-qubit measurements

The rate is the same constant from the six-spin compactness argument
in all three applications. Only the proof needs the particular choice.
-/

namespace TetraStereo.Clar.Hidden.Paper
open Affinity Affinity.Triple Quantum
open scoped Classical
noncomputable section

/-- All guarantees for a single ordered pair of real, orthogonal singlets.

The first distance bound is on the outcome distributions of one copy.
The two cost bounds on finite tests include both conditional expectations
and the copy cap. The second cost implication is Corollary 2. The three-round
upper bound permits a decision tailored to this pair of states. -/
def RoundBounds {I : Type*} [Fintype I] (η : ℝ) (E : I → I → Prop) (n : ℕ)
    (v w : Bits I → ℂ) : Prop :=
  Target E v ∧ Target E w ∧ form v w eye = 0 ∧
  (∀ {Z : Type} [Fintype Z] (s : EffectPlan (Sites I) Z), s.Valid →
    variation (batchRecord s v) (batchRecord s w) ≤ η ^ n) ∧
  (∀ {k x y}, TwoTest v w k x y → ((2 : ℕ) : ℝ)/3 ≤ success x y →
    η⁻¹ ^ n / 3 ≤ x.copies ∧ η⁻¹ ^ n / 3 ≤ y.copies ∧ η⁻¹ ^ n / 3 ≤ (k : ℝ)) ∧
  (∀ {k x y}, TwoTest v w k x y → ((2 : ℕ) : ℝ)/3 ≤ x.accept → y.accept ≤ 1/3 →
    η⁻¹ ^ n / 3 ≤ x.copies ∧ η⁻¹ ^ n / 3 ≤ y.copies ∧ η⁻¹ ^ n / 3 ≤ (k : ℝ)) ∧
  ∃ s : Scheme (Sites I) 3, s.Valid ∧ ∃ D,
    (3 + (3/5 : ℝ)^n)/4 ≤ winChance (schemeTable s v) (schemeTable s w) D ∧
    3/4 < winChance (schemeTable s v) (schemeTable s w) D

open Affinity.Batch

/-- The existing per-pair bound implies the public statement, including
the certification corollary for the same pair and rate. -/
theorem Separation.roundBounds {I : Type*} [Fintype I] {E : I → I → Prop}
    {n : ℕ} {v w : Bits I → ℂ} (p : Separation E n v w) :
    RoundBounds threshold E n v w :=
  ⟨p.plus, p.minus, p.orthogonal, fun s hs => p.single s hs,
    fun t hs => p.cost t hs, fun t hc hs => certification p t hc hs, p.readout⟩

universe u₁ u₂

/-- Theorem 1 and Corollaries 2 and 3. A single rate works for every graph
with a positive number n of disjoint six-cycles alternating in a common
perfect matching. It works for the explicit pair in every valid layout.
Connected solid patches attain n = 7h with exactly 50h sites for every
positive h. -/
theorem round_separation :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    (∀ (I : Type u₁) [Fintype I] (E : I → I → Prop) (n : ℕ),
      0 < n → Sextets E n → ∃ v w, RoundBounds η E n v w) ∧
    (∀ (I : Type u₁) (J : Type u₂) [Fintype I] [Fintype J]
        (E : I → I → Prop) (n : ℕ) (l : Layout I J n),
      l.Valid E → 0 < n → RoundBounds η E n (l.cat false) (l.cat true)) ∧
    ∀ (h : ℕ), 0 < h →
      ∃ (E : (Fin h × Fin 25) → (Fin h × Fin 25) → Prop)
        (a : Chart E) (B : Finset Point),
        Hex.Solid a B ∧
        (∀ v w, Relation.EqvGen (Support.graph E) v w) ∧
        Fintype.card (Sites (Fin h × Fin 25)) = 50*h ∧
        ClarNumber E (7*h) ∧
        ∃ v w, RoundBounds η E (7*h) v w := by
  refine ⟨threshold, threshold_pos, threshold_lt, ?_, ?_, ?_⟩
  · intro I _ E n pos cycles
    obtain ⟨v, w, pair⟩ := separation pos cycles
    exact ⟨v, w, pair.roundBounds⟩
  · intro I J _ _ E n l valid pos
    exact (explicit_pair valid pos).roundBounds
  · intro h pos
    obtain ⟨solid, connected, size, count, v, w, pair⟩ := connected_patches h pos
    exact ⟨Torus.edge h, Torus.chart h, Torus.cells h, solid, connected, size,
      count, v, w, pair.roundBounds⟩

assert_kernel_only round_separation
#print axioms round_separation

end
end TetraStereo.Clar.Hidden.Paper
