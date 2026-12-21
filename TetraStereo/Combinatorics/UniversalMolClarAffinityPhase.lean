module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityProfile

@[expose] public section

/-! # Axis and diagonal phases of the Pauli amplitudes -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

/-- Even parity labels the coordinate axes in the complex plane.
Odd parity labels their bisectors. Zero is allowed in both. -/
def Phase (j : ℕ) (v : ℂ) : Prop := if j % 2 = 0 then v.re = 0 ∨ v.im = 0
    else v.re = v.im ∨ v.re = -v.im

variable {j k : ℕ} {x y : ℂ}

theorem Phase.conj (h : Phase j x) : Phase j (conj x) := by
  unfold Phase at h ⊢
  split_ifs at h ⊢ <;> simp_all [or_comm]

theorem Phase.mul (h : Phase j x) (g : Phase k y) : Phase (j+k) (x*y) := by
  unfold Phase at *
  split_ifs at h g ⊢ <;> try omega
  all_goals rcases h with a|a <;> rcases g with b|b <;>
    simp [a,b]

theorem Phase.prod {K : Type*} (S : Finset K) (t : K → ℕ) (v : K → ℂ)
    (p : ∀ i, Phase (t i) (v i)) : Phase (∑ i ∈ S, t i) (∏ i ∈ S, v i) := by
  induction S using Finset.induction with
  | empty => simp [Phase]
  | @insert a S n ih =>
    rw [sum_insert n,prod_insert n]
    exact (p a).mul ih

theorem Phase.cross (h : Phase j x) (g : Phase j y) :
    (conj x * y).re = 0 ∨ (conj x * y).im = 0 := by
  have e := h.conj.mul g
  simpa only [Phase,ite_eq_left (by omega : (j+j) % 2 = 0)] using e

assert_kernel_only Phase.cross

end
end TetraStereo.Clar.Affinity
