module

public import TetraStereo.Combinatorics.UniversalMolClarObliquePoints

@[expose] public section

/-! # The edge exponent of a doubled matching -/
namespace TetraStereo.Clar.Oblique
open Finset Equiv Columns
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def copies (a b j : I) : ℕ := (if j = a then 1 else 0) + (if j = b then 1 else 0)

def count (d : Double E) (i j : I) :=
  copies ((pair d).1 i) ((pair d).2 i) j

theorem copies_inj {a b c d : I} (eq : ∀ j, copies a b j = copies c d j) :
    s(a,b) = s(c,d) := by
  have a₁ := eq a
  have b₁ := eq b
  have c₁ := eq c
  by_cases h : a = c
  · subst c
    by_cases l : b = d
    · rw [l]
    simp [copies,l] at b₁
  by_cases k : a = d
  · subst d
    by_cases l : b = c
    · rw [l,Sym2.eq_swap]
    simp only [copies,ite_eq_right l,ite_true] at b₁
    omega
  simp [copies,h,k] at a₁

theorem count_injective : Function.Injective (count (E := E)) := by
  intro d e h
  apply Subtype.ext
  rw [←d.property.choose_spec.2.2,←e.property.choose_spec.2.2]
  funext i
  exact copies_inj (fun j => congrFun (congrFun h i) j)

theorem low (d : Double E) (i j : I) : count d i j ≤ 2 := by
  unfold count copies
  split_ifs <;> decide

variable [Fintype I]

theorem row_sum (d : Double E) (i : I) : ∑ j, count d i j = 2 := by
  simp [count,copies,sum_add_distrib]

theorem col_sum (d : Double E) (j : I) : ∑ i, count d i j = 2 := by
  have e (P : Perm I) : ∑ i, (if j = P i then 1 else 0 : ℕ) = 1 := by
    rw [Equiv.sum_comp P (fun k => if j = k then 1 else 0)]
    simp
  rw [show (fun i => count d i j) = fun i =>
      (if j = (pair d).1 i then 1 else 0) + (if j = (pair d).2 i then 1 else 0) from rfl]
  rw [sum_add_distrib,e,e]

theorem balanced : Margins E (count (E := E)) where
  row _ _ _ := (row_sum _ _).trans (row_sum _ _).symm
  col _ _ _ := (col_sum _ _).trans (col_sum _ _).symm
  valid d i j h := by
    by_cases a : j = (pair d).1 i
    · rw [a];exact d.property.choose_spec.1 i
    by_cases b : j = (pair d).2 i
    · rw [b];exact d.property.choose_spec.2.1 i
    simp [count,copies,a,b] at h
  distinct := count_injective

def pattern (W : I → I → ℂ) (P : Perm I) := ∏ i, W i (P i)

theorem terms (W : I → I → ℂ) (d : Double E) : term W (count d) =
    pattern W (pair d).1 * pattern W (pair d).2 := by
  simp only [term,count,copies,pow_add,prod_mul_distrib,pattern]
  simp

theorem full (c : Chart E) (A : Double E → ℂ)
    (zero : ∀ z, ∑ d, A d * term (weights c z) (count d) = 0) : ∀ d, A d = 0 :=
  fun d => honeycomb c balanced low univ A zero d (mem_univ _)

assert_kernel_only balanced
assert_kernel_only full
end
end TetraStereo.Clar.Oblique
