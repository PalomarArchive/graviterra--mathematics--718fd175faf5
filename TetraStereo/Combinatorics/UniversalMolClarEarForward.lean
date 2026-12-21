module

public import TetraStereo.Combinatorics.UniversalMolClarEarTests
public import TetraStereo.Combinatorics.UniversalMolClarPivots

@[expose] public section

/-! # Independence survives fusion along one edge -/
namespace TetraStereo.Clar.Ear
open Finset Equiv Sum Columns
open scoped Classical
noncomputable section
variable {I J : Type*} {E : I → I → Prop} {u v : I} [Fintype I] [Fintype J]

/-- Apply independence after relabeling, allowing repeated columns
provided no two of them have nonzero coefficients. -/
theorem reindex (h : Independent E) (f : J → Double E) (a : J → ℂ)
    (r : ∀ z, ∑ j, a j * entry (f j) z = 0)
    (inj : ∀ i j, a i ≠ 0 → a j ≠ 0 → f i = f j → i = j) : ∀ j, a j = 0 := by
  let b (d : Double E) := ∑ i, if f i = d then a i else 0
  have t (z) : ∑ d, b d * entry d z = 0 := by
    simp only [b,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simpa using r z
  intro j
  by_contra n
  have k := h b t (f j)
  unfold b at k
  rw [sum_eq_single_of_mem j (mem_univ _)] at k
  · exact n (by simpa using k)
  intro i _ ne
  by_cases m : a i = 0
  · simp [m]
  exact ite_eq_right (mt (inj i j m n) ne)

variable (uv : E u v) (h : Independent E) (a : Double (extend E u v) → ℂ)

include h in
theorem single (k : ℕ)
    (r : ∀ z, ∑ d, (if label d = k then a d else 0) * entry (project uv d) z = 0) :
    ∀ d, label d = k → a d = 0 := by
  have eq := reindex h (project uv) (fun d => if label d = k then a d else 0) r
    (by
      intro i j m n e
      exact recover uv e ((of_not_not fun x => m (ite_eq_right x)).trans
        (of_not_not fun x => n (ite_eq_right x)).symm))
  intro d kd
  simpa [kd] using eq d

include uv in
theorem forward (old_rank : Independent E) : Independent (extend E u v) := by
  apply Masks.by_domain
  intro a rel
  have r (z : Bits (More I)) := rel z univ mem_univ
  have z : ∀ d, label d = 0 → a d = 0 := by
    apply single uv old_rank
    intro w
    simpa only [column_zero uv,ite_mul,zero_mul,mul_ite,mul_zero] using r (zero w u)
  have t : ∀ d, label d = 2 → a d = 0 := by
    apply single uv old_rank
    intro w
    by_cases e : w (.inr u) = w (.inl v)
    · simpa only [fun d => column_two uv d w e,ite_mul,zero_mul,mul_ite,mul_zero] using r (two w u)
    · apply sum_eq_zero
      intro d _
      split
      · next k => rw [omitted uv d w e (by omega),mul_zero]
      exact zero_mul _
  have s : ∀ d, label d = 1 → a d = 0 := by
    apply single uv old_rank
    intro w
    by_cases e : w (.inr u) = w (.inl v)
    · refine Eq.trans ?_ (r (all w u))
      apply sum_congr rfl
      intro d _
      rw [column_all uv d w e]
      split
      · rfl
      · next k =>
        have b := label_le d
        rcases (show label d = 0 ∨ label d = 2 by omega) with m|m
        · rw [z d m]
        · rw [t d m]
    · apply sum_eq_zero
      intro d _
      split
      · next k => rw [omitted uv d w e (by omega),mul_zero]
      exact zero_mul _
  intro d
  have b := label_le d
  rcases (show label d = 0 ∨ label d = 1 ∨ label d = 2 by omega) with m|m|m
  · exact z d m
  · exact s d m
  exact t d m

assert_kernel_only reindex
assert_kernel_only forward
end
end TetraStereo.Clar.Ear
