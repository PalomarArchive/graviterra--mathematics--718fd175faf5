module

public import TetraStereo.Combinatorics.UniversalMolClarEarPolynomials

@[expose] public section

/-! # Three old signals visible after the extension

For a decomposition (p,q) into unchanged and path-using drawings,
the old signals p, q and p+q can all be sampled from the new one.
The second signal vanishes when the retained endpoints disagree.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching MvPolynomial Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {u v : I}
  {f : Poly (Sites (More I))} {p q : Poly (Sites I)}

structure Pieces (E : I → I → Prop) (u v : I) (f : Poly (Sites (More I)))
    (p q : Poly (Sites I)) : Prop where
  p_mem : BondSpace E p
  q_mem : BondSpace E q
  decomposition : joint u v * f =
    joint u v * short I * raiseP p + long u v * raiseP q
  first : ∀ z, eval (pt (zero z u)) f = eval (pt z) p
  second : ∀ z : Bits I, z (.inr u) = z (.inl v) → eval (pt (two z u)) f = eval (pt z) q
  together : ∀ z : Bits I, z (.inr u) = z (.inl v) →
    eval (pt (all z u)) f = eval (pt z) p + eval (pt z) q
  vanish : ∀ z : Bits I, z (.inr u) ≠ z (.inl v) → eval (pt z) q = 0

theorem decompose (uv : E u v) (h : BondSpace (extend E u v) f) :
    ∃ p q, Pieces E u v f p q := by
  unfold BondSpace at h
  induction h with
  | zero => exact ⟨0,0,.zero,.zero,by simp,by simp,by simp,by simp,by simp⟩
  | atom k =>
    obtain ⟨A,h,rfl⟩ := k
    let P := (old uv h).val
    have b : BondSpace E (dimer P) := .atom ⟨P,(old uv h).property,rfl⟩
    cases s : changed A u with
    | false =>
      refine ⟨dimer P,0,b,.zero,?_,?_,?_,?_,by simp⟩
      · rw [short_eq uv h s,map_zero,mul_zero,add_zero,mul_assoc]
      · intro z
        simp [eval_dimer,zero_spec uv h,s,P]
      · intro z e
        simp [eval_dimer,two_spec uv h z e,s]
      · intro z e
        simp [eval_dimer,all_spec uv h z e,P]
    | true =>
      refine ⟨0,dimer P,.zero,b,?_,?_,?_,?_,?_⟩
      · rw [long_eq uv h s,map_zero,mul_zero,zero_add]
      · intro z
        simp [eval_dimer,zero_spec uv h,s]
      · intro z e
        simp [eval_dimer,two_spec uv h z e,s,P]
      · intro z e
        simp [eval_dimer,all_spec uv h z e,P]
      · intro z ne
        rw [eval_dimer,ite_eq_right]
        intro m
        have w := m u
        rw [show P u = v from used s] at w
        exact ne w.symm
  | add _ _ g h =>
    obtain ⟨a,b,r⟩ := g
    obtain ⟨c,d,s⟩ := h
    refine ⟨a+c,b+d,.add r.p_mem s.p_mem,.add r.q_mem s.q_mem,?_,?_,?_,?_,?_⟩
    · simp only [mul_add,r.decomposition,s.decomposition,map_add];ring
    · simp [r.first,s.first]
    · intro z e;simp [r.second z e,s.second z e]
    · intro z e;simp only [map_add,r.together z e,s.together z e];ring
    · intro z e;simp [r.vanish z e,s.vanish z e]
  | scale c _ ih =>
    obtain ⟨a,b,r⟩ := ih
    refine ⟨C c * a,C c * b,.scale _ r.p_mem,.scale _ r.q_mem,?_,?_,?_,?_,?_⟩
    · have e := congrArg (C c * ·) r.decomposition
      simp only [raiseP,map_mul,rename_C] at e ⊢
      linear_combination e
    · simp [r.first]
    · intro z e;simp [r.second z e]
    · intro z e;simp [r.together z e,mul_add]
    · intro z e;simp [r.vanish z e]

theorem Pieces.nonzero (d : Pieces E u v f p q) (ne : f ≠ 0) : p ≠ 0 ∨ q ≠ 0 := by
  by_contra! h
  have e := d.decomposition
  rw [h.1,h.2,map_zero,mul_zero,mul_zero,zero_add] at e
  exact mul_ne_zero (joint_ne _ _) ne e

assert_kernel_only decompose
end
end TetraStereo.Clar.Ear
