module

public import TetraStereo.Combinatorics.UniversalMolClarXYZVacant

@[expose] public section

/-! # At equal spectator bits the top double separates from both singles -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {z : Bits I} {A : Pair E → ℂ}

theorem Top.reverse (k : Top c S v u a b) (g : Covered c S)
    (eq : z (.inl a) = z (.inr u)) (s : Bool) :
    Scales c S (fun d => Single s d v b) (toggle z v b) z (-1) := by
  intro d hd p
  have e := k.colored.2.symm
  have rev := at_pair z p.1 e
  by_cases m : z (.inr v) = z (.inl b)
  · rw [blank p.1 m e,neg_zero] at rev
    have orig := blank p.1 m e
    cases s <;> simp [layer] at rev orig <;> simp [value,rev,orig]
  have l : right c u ≠ left c b := by rw [k.match,k.colored.2]; exact k.cross.symm
  have r := across_pair z k.ne (k.toRim.occupy g hd p) (k.occupy_b g hd p) k.cross l
  have z' : z (.inl b) = !z (.inr v) := (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ (Ne.symm m)
  have k' : rmul c z v a * lmul c z u b = 1 := by
    rw [rmul,lmul,k.match,k.colored.2,z',←eq,phase,phase,←mul,opposite _ _ _ _ k.cross.symm,one]
  rw [k',one_mul] at r
  cases s <;> simp [layer] at r rev <;> simp [value,r,rev]

theorem Top.steady (k : Top c S v u a b) (z : Bits I) :
    Scales c S (fun d => Full d v b) (toggle z v b) z 1 := by
  intro d _ p
  rw [value,value,at_pair _ p.1 k.colored.2.symm,at_pair _ p.2 k.colored.2.symm]
  simp

theorem Top.equal (k : Top c S v u a b) (g : Covered c S) (r : Relation c S A)
    (eq : z (.inl a) = z (.inr u)) :
    double c S A v b z = 0 ∧ single c S A v b false z + single c S A v b true z = 0 := by
  have e := decompose k.toRim g r z
  have q := decompose k.toRim g r (toggle z v b)
  unfold single double at e q ⊢
  rw [(k.reverse g eq false).eq A,(k.reverse g eq true).eq A,(k.steady z).eq A] at q
  constructor
  · linear_combination (e+q)/2
  linear_combination (e-q)/2

assert_kernel_only Top.reverse
assert_kernel_only Top.equal
end
end TetraStereo.Clar.XYZ
