module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenContrast

@[expose] public section

/-! # Three posterior classes and their exact masses -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K L : Type*} [Fintype K] [Fintype L] {P Q : K → ℝ} {U V : L → ℝ} {r h g : ℝ}

theorem difference_total (P Q : K → ℝ) : (∑ z, |P z - Q z|) = 2 * variation P Q := by
  rw [variation,←sum_div]
  ring

theorem variation_nonnegative (P Q : K → ℝ) : 0 ≤ variation P Q :=
  sum_nonneg fun _ _ => by positivity

def active (d : ℝ) : ℝ := if d = 0 then 0 else 1

def polarity (d : ℝ) : ℝ := if d = 0 then 0 else if d < 0 then -1 else 1

private theorem one_sign {a b : ℝ} (p : 0 < r) (e : a = b ∨ |a-b| = r*(a+b)) :
    a * active (a-b) = (|a-b|/r + (a-b))/2 ∧
    a * polarity (a-b) = ((a-b)/r + |a-b|)/2 := by
  by_cases c : a=b
  · simp [c,active,polarity]
  have d := sub_ne_zero.mpr c
  have u : |a-b|/r = a+b := by rw [e.resolve_left c,mul_div_cancel_left₀ _ p.ne']
  rw [active,polarity,ite_eq_right d,ite_eq_right d,u]
  refine ⟨by ring,?_⟩
  split
  next t =>
    rw [abs_of_neg t,neg_div] at u
    rw [abs_of_neg t]
    linarith
  next t =>
    rw [abs_of_nonneg (le_of_not_gt t)] at u ⊢
    linarith

theorem Contrast.masses (c : Contrast r P Q) (w : 0 < r)
    (p : Distribution P) (q : Distribution Q) :
    (∑ z, P z * active (P z - Q z)) = variation P Q / r ∧
    (∑ z, P z * polarity (P z - Q z)) = variation P Q := by
  constructor
  · simp only [fun z => (one_sign w (c z)).1,←sum_div,sum_add_distrib,
      sum_sub_distrib,difference_total,p.2,q.2]
    ring
  simp only [fun z => (one_sign w (c z)).2,←sum_div,sum_add_distrib,
    sum_sub_distrib,difference_total,p.2,q.2]
  ring

omit [Fintype K] in
theorem Contrast.flip (c : Contrast r P Q) : Contrast r Q P := by
  intro z
  rw [eq_comm,abs_sub_comm,add_comm]
  exact c z

theorem Contrast.opposite (c : Contrast r P Q) (w : 0 < r)
    (p : Distribution P) (q : Distribution Q) :
    (∑ z, Q z * active (P z - Q z)) = variation P Q / r ∧
    (∑ z, Q z * polarity (P z - Q z)) = -variation P Q := by
  have a (u v : ℝ) : active (v-u) = active (u-v) := by
    simp only [active,sub_eq_zero,eq_comm (a := v) (b := u)]
  have b (u v : ℝ) : polarity (v-u) = -polarity (u-v) := by
    unfold polarity
    rcases lt_trichotomy u v with t|t|t
    · simp [sub_eq_zero,t.ne,t.ne',t,t.asymm]
    · simp [t]
    simp [sub_eq_zero,t.ne,t.ne',t,t.asymm]
  have s : variation Q P = variation P Q :=
    sum_congr rfl fun _ _ => by rw [abs_sub_comm]
  have m := c.flip.masses w q p
  simp only [fun z => a (P z) (Q z),fun z => b (P z) (Q z),
    mul_neg,sum_neg_distrib,s,neg_eq_iff_eq_neg] at m
  exact m

assert_kernel_only Contrast.masses
assert_kernel_only Contrast.opposite

end
end TetraStereo.Clar.Hidden
