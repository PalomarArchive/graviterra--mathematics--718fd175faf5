module

public import TetraStereo.Combinatorics.UniversalMolClarTwinPair

@[expose] public section

/-! # The eastern toggle strip -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E} {g : Gate} {A : Double E → ℂ}

def stripR (c : Chart E) (v i : I) : Prop :=
  i = v ∨ ((c.R v).1 < (c.R i).1 ∧
    ((c.R i).2 = (c.R v).2 ∨ (c.R i).2 = (c.R v).2 - 1))

def stripL (c : Chart E) (v j : I) : Prop :=
  (c.R v).1 < (c.L j).1 ∧ (c.L j).2 = (c.R v).2

omit [Fintype I] in
/-- The only computational edge allowed to leave the strip is va. -/
theorem strip_closed (base : c.L a = c.R v) (z : Stripe.tag c a = true)
    {i j : I} (near : E i j) (tag : Stripe.tag c j = true)
    (away : i = v → j ≠ a) : stripR c v i ↔ stripL c v j := by
  have edge := c.near i j near
  unfold Neighbor at edge
  simp only [Stripe.tag,decide_eq_true_eq,base] at z tag
  unfold stripR stripL
  by_cases e : i = v
  · subst i
    have neq : (c.L j).1 ≠ (c.R v).1 ∨ (c.L j).2 ≠ (c.R v).2 := by
      by_contra! eq
      exact away rfl (c.li ((Prod.ext eq.1 eq.2).trans base.symm))
    simp only [true_or,true_iff]
    omega
  have neq : (c.R i).1 ≠ (c.R v).1 ∨ (c.R i).2 ≠ (c.R v).2 := by
    by_contra! eq
    exact e (c.ri (Prod.ext eq.1 eq.2))
  simp only [e,false_or]
  constructor <;> intro h <;> omega

theorem Front.east (k : Front c S v u a b) (z : Stripe.tag c a = true) :
    Legal c (S.filter fun d => count d v a = 0) (stripR c v) (stripL c v) := by
  constructor
  · intro i j t
    have iv := (k.still (filter_subset _ S) ?_ t).1
    · obtain ⟨d,hd,e,he,ne⟩ := t
      have q : Changes S i j := ⟨d,(mem_filter.mp hd).1,e,(mem_filter.mp he).1,ne⟩
      have r := k.right _ _ q
      have l := k.left _ _ q
      unfold stripR stripL
      exact ⟨not_or.mpr ⟨iv,fun x => (not_lt_of_ge r) x.1⟩,fun x => (not_lt_of_ge l) x.1⟩
    intro d hd e he
    obtain ⟨hd,p⟩ := mem_filter.mp hd
    obtain ⟨he,q⟩ := mem_filter.mp he
    have h := k.row_join hd he
    omega
  intro d hd i j pos tag
  apply strip_closed k.base z (balanced.valid d i j pos) tag
  rintro rfl rfl
  exact pos (mem_filter.mp hd).2

theorem Front.no_level (k : Front c S v u a b) (z : Stripe.tag c a = true)
    (h : Vanishes g c A S) :
    Vanishes g c A (S.filter fun d => count d v a = 0) := by
  apply (k.east z).extend (fun x => x (.inr v) ≠ x (.inl a))
  · intro x
    by_cases e : x (.inr v) = x (.inl a)
    · exact .inr (by simp [toggle,e,stripR,stripL,k.base])
    exact .inl e
  intro x ne
  exact h.restrict fun d _ pos => raw_zero g x z ne pos

assert_kernel_only strip_closed
assert_kernel_only Front.east
assert_kernel_only Front.no_level
end
end TetraStereo.Clar.Twin
