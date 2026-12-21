module

public import TetraStereo.Combinatorics.UniversalMolClarXYZTerms

@[expose] public section

/-! # Elimination when a varying north edge is empty in both layers -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v b : I} {z : Bits I} {A : Pair E → ℂ}

omit [Fintype I] in
theorem off_axis {P : Drawing E} (h : c.L b = north (c.R v)) (n : P.val v ≠ b) :
    right c v ≠ left c (P.val v) := fun e => n (c.li (((colors (P.property v)).mp e).trans h.symm))

theorem empty_at (r : Relation c S A) (h : c.L b = north (c.R v))
    (eq : z (.inr v) = z (.inl b)) :
    contribution c S A (fun d => Empty d v b) z = 0 := by
  rw [←r z,contribution,sum_filter]
  apply sum_congr rfl
  intro d _
  have t : right c v = left c b := by rw [left,h,sn,right]
  by_cases m : d.1.val v = b
  · simp [Empty,m,value,blank m eq t]
  by_cases l : d.2.val v = b
  · simp [Empty,l,value,blank l eq t]
  simp [Empty,m,l]

theorem empty_case (r : Relation c S A) (m : Last c S v) (h : c.L b = north (c.R v))
    {d : Pair E} (hd : d ∈ S) (p : Empty d v b) (z : Bits I) :
    contribution c S A (fun e => Empty e v b) z = 0 := by
  by_cases e : z (.inr v) = z (.inl b)
  · exact empty_at r h e
  let f := fun s => rmul c z v ((layer s d).val v)
  have maps : Scales c S (fun d => Empty d v b) (turn z (.inr v)) z (coeff false (f false) (f true)) := by
    intro q hq pq
    have a : q.1.val v = d.1.val v := fixed_at (s := false) m h hq hd pq.1 p.1
    have b' : q.2.val v = d.2.val v := fixed_at (s := true) m h hq hd pq.2 p.2
    exact factor (s := false) (d := q) (at_R z a (off_axis h p.1)) (at_R z b' (off_axis h p.2))
  have t : turn z (.inr v) (.inr v) = turn z (.inr v) (.inl b) := by
    simp [turn]
    exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ e
  have n : ∀ s, f s ≠ 0 := fun _ => nz _ _ _ _
  exact (mul_eq_zero.mp ((maps.eq A).symm.trans (empty_at r h t))).resolve_left
    (coeff_ne (n false) (n true) _)

theorem vacant_split (bad : ¬Covered c S) (r : Relation c S A) :
    ∃ p : Pair E → Prop, (∃ d ∈ S, p d) ∧ (∃ e ∈ S, ¬ p e) ∧
      ∀ z, contribution c S A p z = 0 := by
  unfold Covered at bad
  push Not at bad
  obtain ⟨v,b,last,h,k,d,hd,p⟩ := bad
  refine ⟨fun e => Empty e v b,⟨d,hd,p⟩,?_,empty_case r last h hd p⟩
  by_contra! f
  obtain ⟨q,hq,l,hl,n⟩ := k
  exact n (by simp [combined,mult,Ne.symm (f q hq).1,Ne.symm (f q hq).2,
    Ne.symm (f l hl).1,Ne.symm (f l hl).2])

assert_kernel_only empty_case
assert_kernel_only vacant_split
end
end TetraStereo.Clar.XYZ
