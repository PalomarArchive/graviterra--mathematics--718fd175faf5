module

public import TetraStereo.Combinatorics.UniversalMolClarXYZTop

@[expose] public section

/-! # When both alternative partners lie in the same row -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u w a b : I} {z : Bits I} {A : Pair E → ℂ}

theorem West.different (h : West c S v a w) (k : Rim c S v a b) :
    right c w ≠ left c a ∧ right c w ≠ right c v := by
  rw [k.colored.1,right,right,h.pos,paint_w]
  exact (show ∀ p, Trio.next p ≠ Trio.tip p ∧ Trio.next p ≠ p by decide +kernel) _

theorem West.invert (h : West c S v a w) (k : Rim c S v a b) (z : Bits I) :
    coeff true (lmul c z w a) (lmul c z v a) =
      -coeff false (lmul c z w a) (lmul c z v a) := by
  obtain ⟨n,q⟩ := h.different k
  simp only [coeff,lmul,phase,ite_true,ite_false,Bool.false_eq_true]
  rw [←adj,←adj,←mul,←mul,exchange _ _ _ _ _ _ k.cross n.symm q.symm,neg]

variable [Fintype I]

def Oppose (c : Chart E) (S : Finset (Pair E)) (v b : I) (y z : Bits I) (m : ℂ) :=
  ∀ s : Bool, Scales c S (fun d => Single s d v b) y z (if s then -m else m)

theorem West.opposite (h : West c S v a w) (k : Rim c S v a b) (g : Covered c S)
    (z : Bits I) : ∃ m ≠ 0, Oppose c S v b (turn z (.inl a)) z m := by
  refine ⟨coeff false (lmul c z w a) (lmul c z v a),coeff_ne (nz _ _ _ _) (nz _ _ _ _) _,?_⟩
  intro s d hd p
  have m := h.other d hd s (fun e => k.ne (e.symm.trans p.1))
  have sc := factor (d := d) (s := s) (at_L z m (h.different k).1) (at_L z (k.occupy g hd p) k.cross)
  cases s
  · exact sc
  rw [h.invert k] at sc
  exact sc

theorem West.full (h : West c S v a w) (k : Rim c S v a b) (z : Bits I) :
    Scales c S (fun d => Full d v b) (turn z (.inl a)) z 1 := by
  intro d hd p
  have m : d.1.val w = a := h.other d hd false (fun e => k.ne (e.symm.trans p.1))
  have n : d.2.val w = a := h.other d hd true (fun e => k.ne (e.symm.trans p.2))
  have r := factor (d := d) (s := false) (at_L z m (h.different k).1) (at_L z n (h.different k).1)
  simpa only [coeff,lmul,Bool.false_eq_true,ite_false,normalized] using r

theorem Top.west_case (k : Top c S v u a b) (h : West c S v a w)
    (g : Covered c S) (r : Relation c S A) (z : Bits I) : double c S A v b z = 0 := by
  by_cases e : z (.inl a) = z (.inr u)
  · exact (k.equal g r e).1
  have t : turn z (.inl a) (.inl a) = turn z (.inl a) (.inr u) := by
    simp [turn]
    exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ e
  have f := (k.equal g r t).1
  rw [double,(h.full k.toRim z).eq A,one_mul] at f
  exact f

assert_kernel_only West.opposite
assert_kernel_only West.full
assert_kernel_only Top.west_case
end
end TetraStereo.Clar.XYZ
