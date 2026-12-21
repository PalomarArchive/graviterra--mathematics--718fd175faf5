module

public import TetraStereo.Combinatorics.UniversalMolClarEmbedding

@[expose] public section

/-! # Separating the two modes of a fused hexagon

Multiplication by the old bond clears the substitution of the
long path, so that all identities hold over the polynomial ring
even at probes where the old bond vanishes.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching MvPolynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {u v : I}

def into : Sites I → Sites (More I) := Sum.map Sum.inl Sum.inl
def raiseP : Poly (Sites I) →ₐ[ℂ] Poly (Sites (More I)) := rename into

theorem raise_inj : Function.Injective (raiseP (I := I)) := by
  apply rename_injective
  rintro (i|i) (j|j) <;> simp [into]

theorem raise_bond (i j : I) : raiseP (bond j i) = bond (.inl j) (.inl i) := by
  simp [raiseP,bond,into]

def short (I : Type*) : Poly (Sites (More I)) :=
  bond (.inr true) (.inr true) * bond (.inr false) (.inr false)
def long (u v : I) : Poly (Sites (More I)) :=
  bond (.inr false) (.inl u) * bond (.inl v) (.inr true) * bond (.inr true) (.inr false)
def joint (u v : I) : Poly (Sites (More I)) := bond (.inl v) (.inl u)

theorem bond_ne (i j : I) : bond i j ≠ 0 := by
  intro e
  have h := congrArg (eval (fun _ => (1:ℂ))) e
  norm_num [bond] at h

theorem short_ne : short I ≠ 0 := mul_ne_zero (bond_ne _ _) (bond_ne _ _)
theorem joint_ne (u v : I) : joint u v ≠ 0 := bond_ne _ _
theorem bond_bar (i j : I) : bar (bond i j) = bond i j := by
  simp [bar,bond,show conj (2:ℂ) = 2 by simp [show (2:ℂ) = 1+1 from one_add_one_eq_two.symm]]
theorem short_bar : bar (short I) = short I := by simp [short,bond_bar]
theorem long_bar (u v : I) : bar (long u v) = long u v := by simp [long,bond_bar]
theorem joint_bar (u v : I) : bar (joint u v) = joint u v := bond_bar _ _
theorem raise_norm (p : Poly (Sites I)) : normSq (raiseP p) = raiseP (normSq p) := by
  simp [normSq,raiseP,bar,map_rename]

variable [Fintype I] {A : Perm (More I)} (uv : E u v) (h : Allowed (extend E u v) A)

theorem short_eq (s : changed A u = false) :
    dimer A = short I * raiseP (dimer (old uv h).val) := by
  have p (i) : A (.inl i) = .inl ((old uv h).val i) := by
    rw [local_rule h,s];simp; rfl
  obtain ⟨x,y⟩ := path h
  simp only [dimer,map_prod,raise_bond,Fintype.prod_sum_type,Fintype.prod_bool,
    p,x,y,s,Bool.false_eq_true,ite_false,short]
  ring

theorem long_eq (s : changed A u = true) :
    joint u v * dimer A = long u v * raiseP (dimer (old uv h).val) := by
  let P := (old uv h).val
  have w : P u = v := used s
  have p : (∏ i ∈ univ.erase u, bond (A (.inl i)) (.inl i)) =
      ∏ i ∈ univ.erase u, (bond (.inl (P i)) (.inl i) : Poly (Sites (More I))) := by
    apply prod_congr rfl
    intro i hi
    rw [local_rule h,ite_eq_right (fun e => (mem_erase.mp hi).1 e.2)]
    rfl
  obtain ⟨x,y⟩ := path h
  have z := of_decide_eq_true s
  rw [dimer,Fintype.prod_sum_type,Fintype.prod_bool,← mul_prod_erase _ _ (mem_univ u),p,
    dimer,map_prod,← mul_prod_erase _ (fun i => raiseP (bond (P i) i)) (mem_univ u)]
  simp only [raise_bond,z,x,y,s,ite_true,w,joint,long]
  ring

assert_kernel_only short_eq
assert_kernel_only long_eq
end
end TetraStereo.Clar.Ear
