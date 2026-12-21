module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBudget

@[expose] public section

/-! # Adaptive tests on fresh copies, with randomization and early stopping -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]

/-- An acceptance test on the pair v,w with a hard cap on the number
of copies and a separate expected count under each hypothesis.

The same decision tree runs on both states. Each basis or local POVM
may vary with every outcome of preceding copies. All on-site effects
on the current copy are fixed before its joint outcome is drawn.
The flag true selects projective spin measurements only. -/
inductive Test (projectiveOnly : Bool) (v w : Bits I → ℂ) : ℕ → Result → Result → Prop
  | stop (k : ℕ) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      Test projectiveOnly v w k ⟨p,0⟩ ⟨p,0⟩
  | random {k : ℕ} {K : Type} [Fintype K] (P : K → ℝ) (p : Distribution P)
      {A B : K → Result} (next : ∀ z, Test projectiveOnly v w k (A z) (B z)) :
      Test projectiveOnly v w k (mix P A 0) (mix P B 0)
  | basis {k : ℕ} (W : Bits I → Product.Row (Sites I)) (h : Product.Basis W)
      {A B : Bits I → Result} (next : ∀ z, Test projectiveOnly v w k (A z) (B z)) :
      Test projectiveOnly v w (k+1) (mix (seen W v) A 1) (mix (seen W w) B 1)
  | localEffects {k : ℕ} {Z : Type} [Fintype Z] (enabled : projectiveOnly = false)
      (M : Sites I → Z → Quantum.Obs Bool) (h : ∀ i, POVM (M i))
      {A B : (Sites I → Z) → Result} (next : ∀ z, Test projectiveOnly v w k (A z) (B z)) :
      Test projectiveOnly v w (k+1) (mix (record M v) A 1) (mix (record M w) B 1)

theorem test_le {J : Type*} [Fintype J] {n k : ℕ} {b : Bool} {x y : Result}
    (l : Layout I J n) (pos : 0 < n) (t : Test b (l.cat false) (l.cat true) k x y) :
    Budget (base b ^ n) k x y := by
  have d := pow_nonneg (base_pos b).le n
  have e := pow_le_one₀ (base_pos b).le (base_lt b).le (n := n)
  induction t with
  | stop k p lo hi =>
    have ok : Proper k ⟨p,0⟩ := ⟨lo,hi,le_rfl,Nat.cast_nonneg _⟩
    refine ⟨ok,ok,?_,?_,?_⟩
    · simpa using pow_le_one₀ (sub_nonneg.mpr e) (sub_le_self 1 d) (n := k)
    · simp
    simp
  | random P p _ ih => exact random_step p d e ih
  | basis W h _ ih =>
    apply observe_step (seen_dist h (l.energy pos false)) (seen_dist h (l.energy pos true)) d e _ ih
    apply (l.projective h).trans
    exact pow_le_pow_left₀ (by norm_num) (by cases b <;> norm_num [base]) n
  | localEffects ok M h _ ih =>
    apply observe_step (record_dist h (l.energy pos false)) (record_dist h (l.energy pos true)) d e _ ih
    rw [ok]
    exact l.povm h

assert_kernel_only test_le

end
end TetraStereo.Clar.Hidden
