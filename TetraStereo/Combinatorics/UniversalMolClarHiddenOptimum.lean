module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenExact
public import TetraStereo.Combinatorics.UniversalMolClarHiddenIncrement

@[expose] public section

/-! # Optimal finite-cap success for the entire adaptive potential class -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)}

theorem Optimal.z_value (e : Optimal E n v w) (k : ℕ) (a b : ℝ) :
    reward (seen (commonZ I) v) (seen (commonZ I) w) k a b = binomial (bias n) a b (2*k) := by
  have d := bias_pos n
  have f := bias_lt e.positive
  have u := coins_dist (t := bias n) (by linarith) f.le
  have z := coins_dist (t := -bias n) (by linarith) (by linarith)
  have p := seen_dist all_z_basis e.first.2.2.1
  have q := seen_dist all_z_basis e.second.2.2.1
  rw [←exact_reward]
  exact le_antisymm (e.equivalence.2.reward_le u z p q k a b)
    (e.equivalence.1.reward_le p q u z k a b)

theorem Optimal.upper (e : Optimal E n v w) (t : Plan E .potential v w k x y) (a b : ℝ) :
    correct a b x y ≤ binomial (bias n) a b (2*k) := by
  rw [←e.z_value]
  exact (e.all_z.mp t).optimal (seen_dist all_z_basis e.first.2.2.1)
    (seen_dist all_z_basis e.second.2.2.1) _ _

theorem Optimal.reaches (e : Optimal E n v w) (k : ℕ) (a b : ℝ) :
    ∃ x y, Repeat (commonZ I) v w k x y ∧ x.copies = (k:ℝ) ∧ y.copies = (k:ℝ) ∧
      correct a b x y = binomial (bias n) a b (2*k) := by
  rw [←e.z_value]
  exact attains (seen_dist all_z_basis e.first.2.2.1) (seen_dist all_z_basis e.second.2.2.1)
    (.stop 1 zero_le_one le_rfl) (.stop 0 le_rfl zero_le_one) (fun t => .more t) _ _ _

theorem Optimal.cap (e : Optimal E n v w) (t : Plan E .potential v w k x y) :
    success x y ≤ majority (bias n) (2*k) := by
  have h := e.upper t 1 1
  rw [majority_eq (bias_pos n).le (bias_lt e.positive).le] at h
  unfold success
  unfold correct at h
  linarith only [h]

theorem Optimal.achieves (e : Optimal E n v w) (k : ℕ) :
    ∃ x y, Repeat (commonZ I) v w k x y ∧ x.copies = (k:ℝ) ∧ y.copies = (k:ℝ) ∧
      success x y = majority (bias n) (2*k) := by
  obtain ⟨x,y,t,c,d,h⟩ := e.reaches k 1 1
  refine ⟨x,y,t,c,d,?_⟩
  rw [majority_eq (bias_pos n).le (bias_lt e.positive).le] at h
  unfold success
  unfold correct at h
  linarith only [h]

theorem Optimal.threshold (e : Optimal E n v w) (k : ℕ) (s : ℝ) :
    (∃ x y, Plan E .potential v w k x y ∧ s ≤ success x y) ↔
      s ≤ majority (bias n) (2*k) := by
  constructor
  · rintro ⟨x,y,t,h⟩
    exact h.trans (e.cap t)
  intro h
  obtain ⟨x,y,t,_,_,g⟩ := e.achieves k
  exact ⟨x,y,t.plan all_z_allowed,h.trans_eq g.symm⟩

assert_kernel_only Optimal.upper
assert_kernel_only Optimal.reaches
assert_kernel_only Optimal.cap
assert_kernel_only Optimal.achieves
assert_kernel_only Optimal.threshold

end
end TetraStereo.Clar.Hidden
