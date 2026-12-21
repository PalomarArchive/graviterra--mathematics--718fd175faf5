module

public import TetraStereo.Combinatorics.UniversalMolClarXYZTransport

@[expose] public section

/-! # Full ordered-product rank in a single Pauli basis -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {A : Pair E → ℂ}

theorem Top.isolate (k : Top c S v u a b) (g : Covered c S) (r : Relation c S A)
    (s : Bool) (z : Bits I) : single c S A v b s z = 0 := by
  by_cases m : Both S v b
  case neg =>
    apply k.propagate g
    intro y e
    have eq := (k.equal g r e).2
    unfold Both at m
    push Not at m
    obtain ⟨t,n⟩ := m
    have emp : single c S A v b t y = 0 :=
      sum_eq_zero fun d hd => (n d (mem_filter.mp hd).1 (mem_filter.mp hd).2).elim
    cases t <;> cases s <;> simp_all only [zero_add,add_zero]
  obtain ⟨w,h⟩|⟨t,h⟩ := k.toRim.alternative g
  · have l (y) : single c S A v b false y + single c S A v b true y = 0 := by
      simpa only [k.west_case h g r,add_zero] using decompose k.toRim g r y
    obtain ⟨q,nq,o⟩ := h.opposite k.toRim g z
    exact o.isolate nq (l z) (l _) s
  apply k.propagate g
  intro y e
  obtain ⟨x,p,q,f,nf,o⟩ := k.second g h m y
  exact o.isolate nf (k.equal g r e).2 (k.equal g r (p.trans (e.trans q.symm))).2 s

theorem partition (big : 1 < S.card) (r : Relation c S A) :
    ∃ p : Pair E → Prop, (∃ d ∈ S, p d) ∧ (∃ e ∈ S, ¬ p e) ∧
      ∀ z, contribution c S A p z = 0 := by
  by_cases g : Covered c S
  case neg => exact vacant_split g r
  obtain ⟨v,u,a,b,k⟩ := top c big
  have n := g v b k.last k.high k.varies
  obtain ⟨d,hd,s,p⟩ := some_single k.varies n
  obtain ⟨e,he,q⟩ := exists_other k.varies n p
  exact ⟨fun d => Single s d v b,⟨d,hd,p⟩,⟨e,he,fun t => t.2 q⟩,k.isolate g r s⟩

theorem independent (r : Relation c S A) : ∀ d ∈ S, A d = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro d hd
    by_cases big : 1 < S.card
    · obtain ⟨p,⟨i,hi,y⟩,⟨j,hj,n⟩,sub⟩ := partition big r
      by_cases f : p d
      · exact ih _ (filter_ssubset.mpr ⟨j,hj,n⟩) sub d (mem_filter.mpr ⟨hd,f⟩)
      exact ih _ (filter_ssubset.mpr ⟨i,hi,not_not.mpr y⟩)
        (split_off r p sub) d (mem_filter.mpr ⟨hd,f⟩)
    let z : Bits I := Sum.elim (fun _ => false) (fun _ => true)
    have m := r z
    rw [sum_eq_single_of_mem d hd] at m
    · exact (mul_eq_zero.mp m).resolve_right (ordered_ne (fun _ _ => away (z := z) (by simp [z])) d)
    intro e he n
    exact (big (one_lt_card.mpr ⟨e,he,d,hd,n⟩)).elim

theorem full (c : Chart E) (zero : ∀ z, ∑ d, A d * ordered (edge c z) d = 0) : A = 0 :=
  funext fun d => independent (c := c) (S := univ) zero d (mem_univ _)

assert_kernel_only Top.isolate
assert_kernel_only partition
assert_kernel_only independent
assert_kernel_only full
end
end TetraStereo.Clar.XYZ
