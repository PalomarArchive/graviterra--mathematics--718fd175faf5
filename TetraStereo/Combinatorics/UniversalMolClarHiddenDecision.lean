module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenReward

@[expose] public section

/-! # A deterministic terminal decision realizes the optimal weighted score -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {a b : ℝ} {k : ℕ} {x y : Result}

theorem attains {F : ℕ → Result → Result → Prop} (p : Distribution P) (q : Distribution Q)
    (yes : F 0 ⟨1,0⟩ ⟨1,0⟩) (no : F 0 ⟨0,0⟩ ⟨0,0⟩)
    (step : ∀ {k : ℕ} {A B : K → Result}, (∀ z, F k (A z) (B z)) →
      F (k+1) (mix P A 1) (mix Q B 1))
    (k : ℕ) (a b : ℝ) :
    ∃ x y, F k x y ∧ x.copies = (k:ℝ) ∧ y.copies = (k:ℝ) ∧
      correct a b x y = reward P Q k a b := by
  induction k generalizing a b with
  | zero =>
    rcases le_total a b with u|u
    · exact ⟨_,_,no,by simp,by simp,by simp [correct,reward,max_eq_right u]⟩
    exact ⟨_,_,yes,by simp,by simp,by simp [correct,reward,max_eq_left u]⟩
  | succ k ih =>
    choose A B t f g e using fun z => ih (a * P z) (b * Q z)
    refine ⟨_,_,step t,constant_cost p f,constant_cost q g,?_⟩
    rw [correct_mix P q,reward]
    exact sum_congr rfl fun z _ => e z

theorem Policy.attains (p : Distribution P) (q : Distribution Q)
    (k : ℕ) (a b : ℝ) :
    ∃ x y, Policy P Q k x y ∧ x.copies = (k:ℝ) ∧ y.copies = (k:ℝ) ∧
      correct a b x y = reward P Q k a b :=
  Hidden.attains p q (.stop 0 1 zero_le_one le_rfl) (.stop 0 0 le_rfl zero_le_one)
    (fun t => .read t) k a b

theorem Garble.reward_le {L : Type*} [Fintype L] {U V : L → ℝ}
    (p : Distribution P) (q : Distribution Q) (u : Distribution U) (v : Distribution V)
    (e : Garble P Q U V) (k : ℕ) (a b : ℝ) : reward U V k a b ≤ reward P Q k a b := by
  obtain ⟨x,y,t,_,_,m⟩ := Policy.attains u v k a b
  exact m.symm.trans_le ((Policy.transfer e t).optimal p q a b)

assert_kernel_only Policy.attains
assert_kernel_only Garble.reward_le

end
end TetraStereo.Clar.Hidden
