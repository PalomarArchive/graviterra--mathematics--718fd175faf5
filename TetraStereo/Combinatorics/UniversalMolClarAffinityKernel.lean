module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBloch

@[expose] public section

/-! # Exact ordered-pair marginal coefficients -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j : Site}

theorem term_cross (f : ∀ k, Frame (F k)) (h : i ≠ j) (u v : Z) {s t : Bool} (ne : s ≠ t) :
    part i j u v (term F s) (term F t) =
      ((2 * weight (F i u) * weight (F j v) *
        (1 + inner (axis i (F i u)) (axis j (F j v))) : ℝ) : ℂ) := by
  rw [term_pair f h]
  unfold expected
  set a := F i u
  set b := F j v
  have e : 2 * weight a * weight b * (1 + inner (axis i a) (axis j b)) =
      2 * (weight a * weight b + weight a * weight b * inner (axis i a) (axis j b)) := by ring
  rw [e,mixed_inner]
  by_cases p : isLeft i = isLeft j
  · simp only [ite_eq_right ne,ite_eq_left p,compressed_exchange]
  simp only [ite_eq_right ne,ite_eq_right p,compressed_tie]

theorem term_self (f : ∀ k, Frame (F k)) (h : i ≠ j) (u v : Z) (s : Bool) :
    part i j u v (term F s) (term F s) =
      ((8 * weight (F i u) * weight (F j v) *
        (1 + if joined s i j then inner (axis i (F i u)) (axis j (F j v)) else 0) : ℝ) : ℂ) := by
  rw [term_pair f h]
  unfold expected
  set a := F i u
  set b := F j v
  by_cases p : joined s i j = true
  · have ne := across s i j p
    have e : 8 * weight a * weight b * (1 + inner (axis i a) (axis j b)) =
        8 * (weight a * weight b + weight a * weight b * inner (axis i a) (axis j b)) := by ring
    simp only [ite_true,ite_eq_left p,compressed_mul,compressed_tie,e,mixed_inner,ite_eq_right ne]
    push_cast
    ring
  simp only [ite_true,ite_eq_right p,compressed_mul,compressed_same]
  push_cast
  ring

/-- Sum over all opposite outcomes at the two chosen sites. -/
theorem aggregate (i j : Site) (a b : (Site → Z) → ℂ) :
    ∑ u, ∑ v, part i j u v a b = ∑ z, conj (a z) * b z := by
  simp only [part,event,sum_filter]
  have flip (u : Z) : (∑ v, ∑ z, if z i = u ∧ z j = v then conj (a z) * b z else 0) =
      ∑ z, ∑ v, if z i = u ∧ z j = v then conj (a z) * b z else 0 := sum_comm
  simp_rw [flip]
  rw [sum_comm]
  simp [ite_and]

assert_kernel_only term_cross
assert_kernel_only term_self

end
end TetraStereo.Clar.Affinity
