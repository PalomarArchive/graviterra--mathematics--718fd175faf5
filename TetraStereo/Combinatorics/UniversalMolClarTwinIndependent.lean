module

public import TetraStereo.Combinatorics.UniversalMolClarTwinResidual

@[expose] public section

/-! # Independence from a single two-axis setting -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E} {g : Gate} {A : Double E → ℂ}

theorem slice {i j : I} (change : Changes S i j) (n : ℕ)
    (occurs : ∃ d ∈ S, count d i j = n)
    (zero : Vanishes g c A (S.filter fun d => count d i j = n)) :
    ∃ T ⊂ S, T.Nonempty ∧ Vanishes g c A T := by
  obtain ⟨d,hd,ok⟩ := occurs
  refine ⟨_,filter_ssubset.mpr ?_,⟨d,mem_filter.mpr ⟨hd,ok⟩⟩,zero⟩
  obtain ⟨p,hp,q,hq,bad⟩ := change
  by_cases h : count p i j = n
  · exact ⟨q,hq,fun e => bad (h.trans e.symm)⟩
  exact ⟨p,hp,h⟩

theorem split (h : Vanishes g c A S) (big : 1 < S.card) :
    ∃ T ⊂ S, T.Nonempty ∧ Vanishes g c A T := by
  obtain ⟨v,u,a,b,k⟩ := front c big
  obtain ⟨p,hp,q,hq,bad⟩ := k.moves
  have swap := k.across
  cases t : Stripe.tag c b with
  | true =>
    by_cases miss : ∃ d ∈ S, count d v b = 0
    · exact slice k.moves 0 miss (k.no_north t h)
    have two : ∃ d ∈ S, count d v b = 2 := by
      by_contra absent
      push Not at miss absent
      have := miss p hp
      have := miss q hq
      have := absent p hp
      have := absent q hq
      have := low p v b
      have := low q v b
      omega
    exact slice k.moves 2 two (k.two_north t h two)
  | false =>
    have z : Stripe.tag c a = true := by cases r : Stripe.tag c a <;> simp_all
    by_cases miss : ∃ d ∈ S, count d v a = 0
    · have change : Changes S v a := by
        refine ⟨p,hp,q,hq,?_⟩
        have := k.row_join hp hq
        omega
      exact slice change 0 miss (k.no_level z h)
    push Not at miss
    have empty : ∃ d ∈ S, count d v b = 0 := by
      by_contra none
      push Not at none
      have := miss p hp
      have := miss q hq
      have := none p hp
      have := none q hq
      have := two_le (row_sum p v) k.ab
      have := two_le (row_sum q v) k.ab
      omega
    exact slice k.moves 0 empty (k.residual t h miss)

theorem independent (h : Vanishes g c A S) : ∀ d ∈ S, A d = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro d hd
    by_cases big : 1 < S.card
    · obtain ⟨T,lt,ne,zero⟩ := split h big
      by_cases mem : d ∈ T
      · exact ih T lt zero d mem
      have rest : Vanishes g c A (S \ T) := by
        intro z
        rw [sum_sdiff_eq_sub lt.1,h z,zero z,sub_self]
      have small : S \ T ⊂ S := by
        obtain ⟨e,he⟩ := ne
        exact ⟨sdiff_subset,fun bad => (mem_sdiff.mp (bad (lt.1 he))).2 he⟩
      exact ih _ small rest d (mem_sdiff.mpr ⟨hd,mem⟩)
    have eq := h (fun _ => false)
    rw [sum_eq_single_of_mem d hd] at eq
    · exact (mul_eq_zero.mp eq).resolve_right (raw_ne g c d)
    intro e he ne
    exact (big (one_lt_card.mpr ⟨e,he,d,hd,ne⟩)).elim

theorem full (g : Gate) (c : Chart E) (A : Double E → ℂ)
    (zero : ∀ z, ∑ d, A d * raw g c z d = 0) : ∀ d, A d = 0 :=
  fun d => independent (S := univ) (g := g) (A := A) (c := c) zero d (mem_univ _)

assert_kernel_only split
assert_kernel_only independent
assert_kernel_only full
end
end TetraStereo.Clar.Twin
