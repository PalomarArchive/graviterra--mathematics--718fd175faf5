module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchTests
public import TetraStereo.Combinatorics.UniversalMolClarHiddenCyclicFrontier

@[expose] public section

/-! # Two rounds of fully adaptive local effects still cost exponential copies -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- The same real orthogonal pair obeys both the Pauli guarantees and the
two-batch lower bound. No restriction on single-site effect ranks. -/
structure TwoRound (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) :
    Prop extends Laboratory E n v w where
  batch_rows : ∀ {Z : Type} [Fintype Z] (r : Batch.Plan (Sites I) Z), r.Valid →
    variation (batchTable r v) (batchTable r w) ≤ threshold ^ n
  batch_effects : ∀ {Z : Type} [Fintype Z] (s : EffectPlan (Sites I) Z), s.Valid →
    variation (batchRecord s v) (batchRecord s w) ≤ threshold ^ n
  two_protocol : ∀ {k x y}, TwoTest v w k x y → Budget (threshold ^ n) k x y

theorem two_round_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : TwoRound E n (l.cat false) (l.cat true) :=
  ⟨laboratory_layout h pos,fun _ p => l.batch_frames p,fun _ p => l.batch_povm p,
    fun t => l.two_protocol pos t⟩

theorem two_round (pos : 0 < n) (h : Sextets E n) : ∃ v w, TwoRound E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,two_round_layout e pos⟩

theorem two_round_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, TwoRound E n v w :=
  two_round pos h.1

theorem TwoRound.batch_event (h : TwoRound E n v w) (t : TwoTest v w k x y) :
    |x.accept - y.accept| ≤ 1 - (1-threshold^n)^k := by
  have a := (h.two_protocol t).exact_cost
  have u := (h.two_protocol (t.complement h.first.2.2.1 h.second.2.2.1)).exact_cost
  simp only [Result.flip] at u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem TwoRound.batch_cost (h : TwoRound E n v w) (t : TwoTest v w k x y)
    (s : 2/3 ≤ success x y) :
    threshold⁻¹ ^ n / 3 ≤ x.copies ∧ threshold⁻¹ ^ n / 3 ≤ y.copies ∧
    threshold⁻¹ ^ n / 3 ≤ (k:ℝ) := by
  have d := pow_pos threshold_pos n
  unfold success at s
  have step (z : ℝ) (u : 1 - threshold ^ n * z ≤ 1 - x.accept + y.accept) :
      threshold⁻¹ ^ n / 3 ≤ z := by
    rw [inv_pow,←one_div,div_right_comm]
    apply (div_le_iff₀ d).mpr
    linarith
  have p := h.two_protocol t
  have a := step _ p.expected_left
  exact ⟨a,step _ p.expected_right,a.trans p.left.budget⟩

theorem solid_two_round (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, TwoRound (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    two_round_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only two_round
assert_kernel_only two_round_clar
assert_kernel_only TwoRound.batch_event
assert_kernel_only TwoRound.batch_cost
assert_kernel_only solid_two_round

end
end TetraStereo.Clar.Hidden
