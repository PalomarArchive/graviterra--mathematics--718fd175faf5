module

public import TetraStereo.Combinatorics.UniversalMolClarEarRows

@[expose] public section

/-! # Filtering columns by use of the new path -/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {u v : I} [Fintype I]

theorem pair_test {P Q : Perm I} (d : Double E) (h : code P Q = d.val) (z : Bits I) :
    compatible d z ↔ fits P z ∧ fits Q z := by
  have e := congrArg (eval (pt z)) (factor P Q d h)
  rw [corner,map_mul,eval_dimer,eval_dimer,entry] at e
  split_ifs at e <;> simp_all

variable (uv : E u v) (d : Double (extend E u v)) (z : Bits I)

theorem projected : compatible (project uv d) z ↔
    fits (old uv (left d).property).val z ∧ fits (old uv (right d).property).val z :=
  pair_test _ rfl _

omit [Fintype I] in
theorem level_zero :
    label d = 0 ↔ changed (left d).val u = false ∧ changed (right d).val u = false := by
  unfold label
  cases changed (left d).val u <;> cases changed (right d).val u <;> decide

omit [Fintype I] in
theorem level_two :
    label d = 2 ↔ changed (left d).val u = true ∧ changed (right d).val u = true := by
  unfold label
  cases changed (left d).val u <;> cases changed (right d).val u <;> decide

theorem column_zero :
    entry d (zero z u) = if label d = 0 then entry (project uv d) z else 0 := by
  have h : compatible d (zero z u) ↔ label d = 0 ∧ compatible (project uv d) z := by
    change fits (left d).val _ ∧ fits (right d).val _ ↔ _
    rw [zero_spec uv (left d).property,zero_spec uv (right d).property,
      level_zero,projected]
    tauto
  rw [entry,entry,h]
  split_ifs <;> simp_all

theorem column_two (e : z (.inr u) = z (.inl v)) :
    entry d (two z u) = if label d = 2 then entry (project uv d) z else 0 := by
  have h : compatible d (two z u) ↔ label d = 2 ∧ compatible (project uv d) z := by
    change fits (left d).val _ ∧ fits (right d).val _ ↔ _
    rw [two_spec uv (left d).property z e,two_spec uv (right d).property z e,
      level_two,projected]
    tauto
  rw [entry,entry,h]
  split_ifs <;> simp_all

theorem column_all (e : z (.inr u) = z (.inl v)) :
    entry d (all z u) = entry (project uv d) z := by
  have h : compatible d (all z u) ↔ compatible (project uv d) z := by
    change fits (left d).val _ ∧ fits (right d).val _ ↔ _
    rw [all_spec uv (left d).property z e,all_spec uv (right d).property z e,projected]
  rw [entry,entry,h]

theorem omitted (e : z (.inr u) ≠ z (.inl v)) (n : label d ≠ 0) :
    entry (project uv d) z = 0 := by
  have no (A : Drawing (extend E u v)) (h : fits (old uv A.property).val z) :
      changed A.val u = false := by
    by_contra! k
    have a : (old uv A.property).val u = v := used (Bool.eq_true_of_not_eq_false k)
    have b := h u
    rw [a] at b
    exact e b.symm
  rw [entry,projected,ite_eq_right]
  exact fun h => n ((level_zero d).mpr ⟨no _ h.1,no _ h.2⟩)

assert_kernel_only column_zero
assert_kernel_only column_two
assert_kernel_only column_all
assert_kernel_only omitted
end
end TetraStereo.Clar.Ear
