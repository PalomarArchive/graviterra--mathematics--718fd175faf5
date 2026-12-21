module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBernoulli

@[expose] public section

/-! # A gap in likelihood ratios forces a state-independent two-output channel -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {r b : Bool} {n : ℕ}

def Separated (r : Bool) (P Q : K → ℝ) : Prop :=
  ∀ z, P z ≤ 3/5 * Q z ∨ peak r * Q z ≤ P z

private theorem coins_for {u v : ℝ} (s : peak r * v ≤ u) (t : 1-u ≤ 3/5*(1-v)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
      high r false = a+b*u ∧ high r true = a+b*v := by
  have w : 0 < u-v := by cases r <;> norm_num [peak] at s <;> linarith
  refine ⟨(u*high r true - v*high r false)/(u-v),(high r false - high r true)/(u-v),
    div_nonneg ?_ w.le,div_nonneg ?_ w.le,?_,?_,?_⟩
  · cases r <;> norm_num [high,peak] at * <;> linarith
  · cases r <;> norm_num [high]
  · rw [←add_div,div_le_iff₀ w]
    cases r <;> norm_num [high] <;> linarith
  · field_simp
    ring
  field_simp
  ring

private theorem randomize (p : Distribution P) (T : K → Prop) {a b : ℝ} (s : Bool)
    (h : high r s = a+b*(∑ z, if T z then P z else 0)) (c : Bool) :
    flipLaw r s c =
      ∑ z, P z * (if c then (a+b*(if T z then 1 else 0)) else 1-(a+b*(if T z then 1 else 0))) := by
  have e : (∑ z, P z * (a+b*(if T z then 1 else 0))) = high r s := by
    conv_rhs => rw [h,mul_sum,←one_mul a,←p.2,Finset.sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    split <;> ring
  cases c
  · simpa only [flipLaw,Bool.false_eq_true,ite_false,mul_sub,mul_one,sum_sub_distrib,p.2]
      using congrArg (1 - ·) e.symm
  exact e.symm

theorem Separated.channel (p : Distribution P) (q : Distribution Q)
    (e : Separated r P Q) : Garble P Q (flipLaw r false) (flipLaw r true) := by
  let T := fun z => peak r * Q z ≤ P z
  let u := ∑ z, if T z then P z else 0
  let v := ∑ z, if T z then Q z else 0
  have s : peak r * v ≤ u := by
    unfold u v
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    by_cases t : T z
    · simpa only [ite_eq_left t] using (show peak r * Q z ≤ P z from t)
    simp [t]
  have t : 1-u ≤ 3/5*(1-v) := by
    unfold u v
    conv_lhs => rw [←p.2,←sum_sub_distrib]
    conv_rhs => rw [←q.2,←sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro z _
    by_cases a : T z
    · simp [a]
    simpa only [ite_eq_right a,sub_zero] using (e z).resolve_right a
  obtain ⟨a,b,l,g,k,x,y⟩ := coins_for s t
  refine ⟨fun z c => if c then (a+b*(if T z then 1 else 0)) else 1-(a+b*(if T z then 1 else 0)),
    fun z => ?_,randomize p T false x,randomize q T true y⟩
  constructor
  · intro c
    cases c <;> by_cases f : T z <;> simp [f] <;> linarith
  simp

assert_kernel_only Separated.channel

end
end TetraStereo.Clar.Hidden
