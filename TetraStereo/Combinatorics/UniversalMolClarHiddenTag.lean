module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBalancedMean

@[expose] public section

/-! # Reading the likelihood ratio from a deterministic class label -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

def Layout.tag (r : Bool) (z : Bits I) := fun k => commonFlag r ((l.groups z).1 k)

def ratioWord (r : Bool) {n : ℕ} (c : Fin n → Bool) := ∏ k, ratioAt r (c k)

def attenuation (r : Bool) {n : ℕ} (c : Fin n → Bool) := min (ratioWord r c) 1

theorem ratioWord_pos (r : Bool) (c : Fin n → Bool) : 0 < ratioWord r c :=
  prod_pos fun _ _ => ratioAt_pos _ _

theorem attenuation_pos (r : Bool) (c : Fin n → Bool) : 0 < attenuation r c :=
  lt_min (ratioWord_pos _ _) zero_lt_one

omit [Fintype I] [Fintype J] in
theorem Layout.flag (r : Bool) (z : Bits I) (c : Fin n → Bool) :
    l.project (fun _ => marker r) z c = if l.tag r z = c then 1 else 0 := by
  by_cases h : l.tag r z = c
  · subst c
    simp [Layout.project,Layout.tag,marker]
  rw [ite_eq_right h]
  obtain ⟨k,w⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ k) (ite_eq_right w)

omit [Fintype J] in
theorem Layout.collect (r : Bool) (w : (Fin n → Bool) → ℝ) (A : Bits I → ℝ) :
    (∑ z, w (l.tag r z) * A z) =
      ∑ c, w c * ∑ z, A z * l.project (fun _ => marker r) z c := by
  simp only [l.flag,mul_sum,mul_ite,mul_zero,mul_one]
  rw [sum_comm]
  simp

theorem Layout.labeled (h : l.hinges r F) (z : Bits I) :
    table F (l.branch false) z = ratioWord r (l.tag r z) * table F (l.branch true) z := by
  rw [l.factor_law,l.factor_law]
  simp only [fun k => (h k).label,prod_mul_distrib,ratioWord,Layout.tag,mul_assoc]

theorem trials_ratio (r : Bool) (c : Fin n → Bool) :
    trials r false c = ratioWord r c * trials r true c := by
  simp only [trials,flip_ratio,prod_mul_distrib,ratioWord]

theorem Layout.likelihood (f : ∀ i, Frame (F i)) (h : l.hinges r F) :
    (∑ z, attenuation r (l.tag r z) * table F (l.branch true) z) = branchMass r n := by
  rw [l.collect,branchMass]
  refine sum_congr rfl fun c _ => ?_
  rw [←l.trials f (fun k => (h k).extract),trials_ratio,attenuation,
    min_mul_of_nonneg _ _ (trial_pos r true c).le,one_mul]

theorem Layout.retained (f : ∀ i, Frame (F i)) (h : l.hinges r F) :
    0 ≤ ∑ z, attenuation r (l.tag r z) * (l.curve F z).re := by
  rw [l.collect r (attenuation r) (fun z => (l.curve F z).re)]
  exact sum_nonneg fun _ _ => mul_nonneg (attenuation_pos _ _).le (l.curve_mean f h _)

assert_kernel_only Layout.likelihood
assert_kernel_only Layout.retained

end
end TetraStereo.Clar.Hidden
