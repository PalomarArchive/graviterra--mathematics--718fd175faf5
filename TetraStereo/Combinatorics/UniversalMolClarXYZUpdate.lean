module

public import TetraStereo.Combinatorics.UniversalMolClarXYZColor

@[expose] public section

/-! # Multipliers for one toggled site and a toggled north pair -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {i j u a : I}

def lmul (c : Chart E) (z : Bits I) (i j : I) :=
  phase (right c i) (left c j) (z (.inr i)) (z (.inl j))
def rmul (c : Chart E) (z : Bits I) (i j : I) :=
  phase (left c j) (right c i) (z (.inl j)) (z (.inr i))

def toggle (z : Bits I) (i j : I) := turn (turn z (.inl j)) (.inr i)

theorem cross_L (z : Bits I) (h : right c i ≠ left c j) :
    edge c (turn z (.inl j)) i j = lmul c z i j * edge c z i j := by
  simp only [edge,turn,Function.update_of_ne (show Sum.inr i ≠ (Sum.inl j : Sites I) by simp),
    Function.update_self,flip _ _ _ _ h,mul,lmul,phase]

theorem cross_R (z : Bits I) (h : right c i ≠ left c j) :
    edge c (turn z (.inr i)) i j = rmul c z i j * edge c z i j := by
  simp only [edge,turn,Function.update_of_ne (show Sum.inl j ≠ (Sum.inr i : Sites I) by simp),
    Function.update_self,rmul,phase]
  rw [edge_swap,flip _ _ _ _ h.symm,neg,mul,edge_swap (right c i) (left c j),neg,mul_neg]

theorem axial (z : Bits I) (h : right c i = left c j) :
    edge c (toggle z i j) i j = -edge c z i j := by
  simp [edge,toggle,turn,h,self_flip,neg]

variable [Fintype I] {P : Drawing E}
def response (c : Chart E) (z : Bits I) (P : Drawing E) := Oblique.pattern (edge c z) P.val

theorem at_edge {y z : Bits I} (p : P.val i = j) {s : ℂ}
    (h : edge c y i j = s * edge c z i j)
    (o : ∀ k l, k ≠ i → l ≠ j → edge c y k l = edge c z k l) :
    response c y P = s * response c z P := by
  rw [response,response,Oblique.pattern,Oblique.pattern,
    ←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ (fun k => edge c z k (P.val k)) (mem_univ i),
    ←mul_assoc,p,h]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have n := (mem_erase.mp hk).1
  exact o _ _ n (fun q => n (P.val.injective (q.trans p.symm)))

theorem at_L (z : Bits I) (p : P.val i = j) (h : right c i ≠ left c j) :
    response c (turn z (.inl j)) P = lmul c z i j * response c z P := by
  refine at_edge p (cross_L z h) ?_
  intro k l _ n
  simp [edge,turn,n]

theorem at_R (z : Bits I) (p : P.val i = j) (h : right c i ≠ left c j) :
    response c (turn z (.inr i)) P = rmul c z i j * response c z P := by
  refine at_edge p (cross_R z h) ?_
  intro k l n _
  simp [edge,turn,n]

theorem at_pair (z : Bits I) (p : P.val i = j) (h : right c i = left c j) :
    response c (toggle z i j) P = -response c z P := by
  rw [←neg_one_mul]
  refine at_edge p (by rw [axial z h,neg_one_mul]) ?_
  intro k l n m
  simp [edge,toggle,turn,n,m]

theorem across_pair (z : Bits I) (n : a ≠ j) (p : P.val i = a) (q : P.val u = j)
    (r : right c i ≠ left c a) (l : right c u ≠ left c j) :
    response c (toggle z i j) P = rmul c z i a * lmul c z u j * response c z P := by
  rw [toggle,at_R _ p r,at_L _ q l,mul_assoc]
  simp [rmul,turn,n]

theorem value (c : Chart E) (z : Bits I) (d : Pair E) :
    ordered (edge c z) d = response c z d.1 * conj (response c z d.2) := by
  rw [ordered,mono_term,mono_term];rfl

assert_kernel_only at_L
assert_kernel_only at_R
assert_kernel_only at_pair
assert_kernel_only across_pair
end
end TetraStereo.Clar.XYZ
