module

public import TetraStereo.Replication.DelayEquality

@[expose] public section

/-!
# Empirical distributions and pairwise exclusions

A nonempty word gives a point of the probability simplex. Exclusions are
tested only at these points and impose no separate restrictions on entries
of the real gain table.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

-- Use the same set of coordinate functions as GraphMargin.probability.
set_option linter.deprecated false
universe u v
variable {I : Type u} {J : Type v} [Fintype J]

/-- Frequencies of a word. Only positive lengths represent distributions. -/
def empirical (w : J → ℕ) (j : J) : ℝ := (w j : ℝ) / (↑(∑ k, w k) : ℝ)

/-- Pairwise exclusion on empirical distributions up to the prescribed
sample size for each distinct pair of rows. Repeated probes are allowed. -/
def EmpiricalExclusion (G : Graph I) (g : I → J → ℝ) : Prop :=
  ∀ i k, i ≠ k → ∀ w : J → ℕ, 0 < ∑ j, w j → (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * empirical w j) ≤ 0 ∨ (∑ j, g k j * empirical w j) ≤ 0

private theorem sum_quotient (a : J → ℝ) (b : ℝ) :
    (∑ j, a j / b) = (∑ j, a j) / b := by
  simp only [div_eq_mul_inv, sum_mul]

/-- A positive sample size makes the frequency vector a probability distribution. -/
theorem empirical_mem (w : J → ℕ) (hw : 0 < ∑ j, w j) :
    empirical w ∈ stdSimplex ℝ J := by
  have pos : (0 : ℝ) < ↑(∑ j, w j) := by exact_mod_cast hw
  refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) pos.le, ?_⟩
  simp only [empirical, sum_quotient, ← Nat.cast_sum]
  exact div_self pos.ne'

/-- The score at an empirical distribution is the raw score per observation. -/
theorem empirical_score (a : J → ℝ) (w : J → ℕ) :
    (∑ j, a j * empirical w j) = (∑ j, a j * (w j : ℝ)) / (↑(∑ j, w j) : ℝ) := by
  simp only [empirical, ← mul_div_assoc, sum_quotient]

variable {G : Graph I} {g : I → J → ℝ}

/-- Clearing a positive sample size recovers the raw pair tests. The
zero word loses on every row, so adding its test imposes no restriction. -/
theorem empiricalExclusion_iff :
    EmpiricalExclusion G g ↔
      ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0 := by
  constructor
  · intro h i k ne w small
    by_cases pos : 0 < ∑ j, w j
    · have hp : (0 : ℝ) < ↑(∑ j, w j) := by exact_mod_cast pos
      simpa only [empirical_score, div_le_iff₀ hp, zero_mul] using h i k ne w pos small
    have zero (j : J) : w j = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (le_of_not_gt pos))
    simp [zero]
  · intro h i k ne w pos small
    have hp : (0 : ℝ) < ↑(∑ j, w j) := by exact_mod_cast pos
    simpa only [empirical_score, div_le_iff₀ hp, zero_mul] using h i k ne w small

/-- The test at each simplex vertex forces at most one positive entry per column. -/
theorem EmpiricalExclusion.single (h : EmpiricalExclusion G g) (i k : I) (j : J)
    (hi : 0 < g i j) (hk : 0 < g k j) : i = k := by
  classical
  by_contra ne
  have pair := empiricalExclusion_iff.mp h i k ne
    (fun t => if t = j then 1 else 0) (by simp)
  simp [hi.not_ge, hk.not_ge] at pair

/-- Every table obeying the empirical exclusions becomes legal by
dividing each row by a positive constant, even when the probe type is empty. -/
theorem EmpiricalExclusion.rescale (h : EmpiricalExclusion G g) :
    ∃ c : I → ℝ, (∀ i, 0 < c i) ∧ Legal G (fun i j => g i j / c i) := by
  let c := fun i => 1 + ∑ j, |g i j|
  have hc (i : I) : 0 < c i :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · intro i j
    apply (div_le_one (hc i)).mpr
    exact (le_abs_self _).trans ((single_le_sum (f := fun j => |g i j|)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))
  · intro i k j hi hk
    exact h.single i k j ((div_pos_iff_of_pos_right (hc i)).mp hi)
      ((div_pos_iff_of_pos_right (hc k)).mp hk)
  · intro i k ne w small
    simp only [div_mul_eq_mul_div, sum_quotient, div_le_iff₀ (hc i),
      div_le_iff₀ (hc k), zero_mul]
    exact empiricalExclusion_iff.mp h i k ne w small

/-- The shortest sample size in the common open half-spaces is the minimum
total path count. An ordered table on the rows attains it, scoring its
positive reciprocal on every row. The lower bound allows any finite probe
type and any real table satisfying only the empirical pair tests. -/
theorem empirical_delay [Fintype I] [Nonempty I] (G : Graph I) :
    (∃ f, Cheapest G f ∧ EmpiricalExclusion G (gains (ordered G f)) ∧
      (∑ i, paths G f i) = pathMinimum G ∧ 0 < pathMinimum G ∧
      empirical (paths G f) ∈ stdSimplex ℝ I ∧
      ∀ i, (∑ j, gains (ordered G f) i j * empirical (paths G f) j) =
        1 / (pathMinimum G : ℝ)) ∧
    ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), EmpiricalExclusion G g →
      ∀ w : J → ℕ, 0 < ∑ j, w j → (∀ i, 0 < ∑ j, g i j * empirical w j) →
        pathMinimum G ≤ ∑ j, w j := by
  obtain ⟨f, hf, legal, unit, lower⟩ := unrestricted_delay.{u,v} G
  have size : (∑ i, paths G f i) = pathMinimum G := by
    symm
    apply IsLeast.csInf_eq
    refine ⟨⟨f, hf.1, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hf.2 t ht
  have positive : 0 < ∑ i, paths G f i := by
    apply sum_pos _ univ_nonempty
    intro i _
    rw [paths]
    omega
  refine ⟨⟨f, hf, empiricalExclusion_iff.mpr legal.block, size, size ▸ positive,
    empirical_mem _ positive, ?_⟩, ?_⟩
  · intro i
    rw [empirical_score, unit, size]
  · intro J _ g h w pos win
    obtain ⟨c, hc, hg⟩ := h.rescale
    rw [← size]
    apply lower _ hg w
    intro i
    simp only [div_mul_eq_mul_div, sum_quotient, div_pos_iff_of_pos_right (hc i)]
    have hp : (0 : ℝ) < ↑(∑ j, w j) := by exact_mod_cast pos
    simpa only [empirical_score, div_pos_iff_of_pos_right hp] using win i

#print axioms empirical_mem
#print axioms empirical_score
#print axioms empiricalExclusion_iff
#print axioms EmpiricalExclusion.single
#print axioms EmpiricalExclusion.rescale
#print axioms empirical_delay
end Replication.GraphMargin
end
