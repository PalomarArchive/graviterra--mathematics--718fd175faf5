module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortMoments
public import TetraStereo.Combinatorics.UniversalMolPortReduction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact certificate for reconstruction by separating reciprocal integers

Any statistic whose sum is determined by the measured moments can
separate the fixed stratum. Every other summand must lie in [0,1].
The difference of the two errors is at most one population size.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {I G : Type} [DecidableEq I] [Group G] [Fintype G]

theorem error_bounds (p : G →* Equiv.Perm I) (s : Finset I)
    (P : ℚ → ℚ) (good : ∀ d : ℕ, 1 < d → 0 ≤ P (d : ℚ)⁻¹ ∧ P (d : ℚ)⁻¹ ≤ 1) :
    0 ≤ (∑ i ∈ s, P (freq p i)) - fixedCount p s * P 1 ∧
    (∑ i ∈ s, P (freq p i)) - fixedCount p s * P 1 ≤ s.card := by
  classical
  let delta (i : I) := P (freq p i) - if ∀ g, p g i = i then P 1 else 0
  have unit (i : I) : 0 ≤ delta i ∧ delta i ≤ 1 := by
    obtain ⟨d,pos,e,one⟩ := freq_inv p i
    by_cases fixed : ∀ g, p g i = i
    · simp [delta,e,fixed,one.mpr fixed]
    have ne := mt one.mp fixed
    simpa [delta,e,fixed] using good d (by omega)
  have sum : ∑ i ∈ s, delta i = (∑ i ∈ s, P (freq p i)) - fixedCount p s * P 1 := by
    simp only [delta,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,fixedCount]
    congr 5
  rw [← sum]
  refine ⟨Finset.sum_nonneg fun i _ => (unit i).1,?_⟩
  simpa using Finset.sum_le_sum (s := s) (fun i _ => (unit i).2)

private theorem separate_integer (a b : ℕ) (u v c : ℚ)
    (eu : 0 ≤ u - a * c) (hu : u - a * c < |c|)
    (ev : 0 ≤ v - b * c) (hv : v - b * c < |c|) (e : u = v) : a ≤ b := by
  by_contra! ne
  have lt : (b : ℚ) + 1 ≤ a := by exact_mod_cast ne
  rcases le_total 0 c with pos | neg
  · rw [abs_of_nonneg pos] at hv
    linarith [mul_le_mul_of_nonneg_right lt pos]
  · rw [abs_of_nonpos neg] at hu
    linarith [mul_le_mul_of_nonpos_right lt neg]

theorem certificate [Fintype I] (k : ℕ)
    (P : ℚ → ℚ) (good : ∀ d : ℕ, 1 < d → 0 ≤ P (d : ℚ)⁻¹ ∧ P (d : ℚ)⁻¹ ≤ 1)
    (large : (Fintype.card I : ℚ) < |P 1|)
    (moment : ∀ (s t : Finset I) (f g : I → ℚ),
      (∀ j : ℕ, j ≤ k → ∑ i ∈ s, (f i)^j = ∑ i ∈ t, (g i)^j) →
      ∑ i ∈ s, P (f i) = ∑ i ∈ t, P (g i)) : Determines I k := by
  intro H _ _ a c s t h
  have small (v : Finset I) : (v.card : ℚ) < |P 1| :=
    lt_of_le_of_lt (by exact_mod_cast v.card_le_univ) large
  have e := moment s t _ _ (moments a c s t k h)
  obtain ⟨u,l⟩ := error_bounds a s P good
  obtain ⟨v,r⟩ := error_bounds c t P good
  exact Nat.le_antisymm
    (separate_integer _ _ _ _ _ u (l.trans_lt (small _)) v (r.trans_lt (small _)) e)
    (separate_integer _ _ _ _ _ v (r.trans_lt (small _)) u (l.trans_lt (small _)) e.symm)

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
