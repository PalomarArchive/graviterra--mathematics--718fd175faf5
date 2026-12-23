module

public import TetraStereo.Replication.DelayEquality

@[expose] public section

/-!
# Constant edge weights

Every vertex contributes its singleton and extends every earlier path
in `q` ways. The order may have gaps, so the exponent is the number of
predecessors, measured from zero.
-/
namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I] (G : Graph I) (q : ℕ)
    (base : ∀ i j, i ≠ j → G.q i j = q) (f : I → ℕ) (hf : Function.Injective f)

include base in
private theorem uniform_step (i : I) :
    paths G f i = 1 + q * ∑ j ∈ univ.filter (fun j => f j < f i), paths G f j := by
  rw [paths, mul_sum, sum_filter]
  apply congrArg (1 + ·)
  apply sum_congr rfl
  intro j _
  by_cases h : f j < f i
  · rw [dite_eq_left h, ite_eq_left h, base i j (fun e => h.ne (congrArg f e.symm))]
  · rw [dite_eq_right h, ite_eq_right h]

include base hf in
private theorem uniform_prefix (s : Finset I)
    (down : ∀ i ∈ s, ∀ j, f j < f i → j ∈ s) :
    (∑ i ∈ s, paths G f i) = ∑ k ∈ range s.card, (q+1)^k := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i,hi,top⟩ := exists_max_image s f hs
    have before (j : I) : j ∈ s.erase i ↔ f j < f i := by
      rw [mem_erase]
      exact ⟨fun ⟨ne,hj⟩ => lt_of_le_of_ne (top j hj) (hf.ne ne),
        fun lt => ⟨fun e => lt.ne (congrArg f e), down i hi j lt⟩⟩
    have prev := ih (s.erase i) (erase_ssubset hi) fun j hj k hk =>
      (before k).mpr (hk.trans ((before j).mp hj))
    have eq : s.erase i = univ.filter fun j => f j < f i := by
      ext j
      simp only [before, mem_filter, mem_univ, true_and]
    rw [← sum_erase_add _ _ hi, uniform_step G q base f i, ← eq, prev,
      ← card_erase_add_one hi, sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    ring

include base hf in
/-- The path count ending at a vertex of zero-based rank `r` is `(q+1)^r`. -/
theorem uniform_paths (i : I) :
    paths G f i = (q+1)^(univ.filter fun j => f j < f i).card := by
  rw [uniform_step G q base f i, uniform_prefix G q base f hf]
  · apply Nat.add_left_cancel (n := ∑ k ∈ range (univ.filter fun j => f j < f i).card, (q+1)^k)
    rw [← sum_range_succ, sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    ring
  · intro j hj k hk
    exact mem_filter.mpr ⟨mem_univ k, hk.trans (mem_filter.mp hj).2⟩

include base hf in
/-- Every injective order has the same cost, even for an empty vertex set
or zero edge weight. -/
theorem uniform_sum :
    (∑ i, paths G f i) = ∑ k ∈ range (Fintype.card I), (q+1)^k := by
  simpa using uniform_prefix G q base f hf univ (fun _ _ _ _ => mem_univ _)

/-- For a common prohibited length `h ≥ 1`, the minimum strict winning
length over all legal tables is the sum of the first `card I` powers of `h`. -/
theorem constant_delay (G : Graph I) (h : ℕ) (hh : 1 ≤ h)
    (base : ∀ i j, i ≠ j → G.q i j = h-1) :
    integerDelay G = ∑ k ∈ range (Fintype.card I), h^k := by
  rw [integerDelay_eq_pathMinimum]
  obtain ⟨f,hf⟩ := exists_cheapest G
  have cost := uniform_sum G (h-1) base f hf.1
  rw [Nat.sub_add_cancel hh] at cost
  apply IsLeast.csInf_eq
  refine ⟨⟨f,hf.1,cost⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact cost.symm.trans_le (hf.2 t ht)

/-- With three rows and pair tests through length three, the exact minimum
is `1 + 3 + 9 = 13`. -/
theorem constant_delay_three (G : Graph I) (size : Fintype.card I = 3)
    (base : ∀ i j, i ≠ j → G.q i j = 2) : integerDelay G = 13 := by
  rw [constant_delay G 3 (by decide) base, size]
  decide

#print axioms uniform_paths
#print axioms uniform_sum
#print axioms constant_delay
#print axioms constant_delay_three
end Replication.GraphMargin
