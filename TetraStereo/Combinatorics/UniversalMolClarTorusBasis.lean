module

public import TetraStereo.Combinatorics.UniversalMolClarTorusCode
public import TetraStereo.Combinatorics.UniversalMolClarSupportConfinement

@[expose] public section

/-! # The code vectors are physical matching expansions

Every noncrossing stack is a drawing on the connected graph as well
as on its disjoint subgraph. The product-state expansion uses only
these drawings.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Matching Bonds
variable {h : ℕ}

def root : Drawing Patch50.G.edge :=
  ⟨Circle.asPerm Circle.P Circle.valid.1,Circle.valid.1.2⟩
def plus : Drawing Patch50.G.edge :=
  ⟨Circle.asPerm Circle.Q Circle.valid.2.1,Circle.valid.2.1.2⟩
def minus : Drawing Patch50.G.edge :=
  ⟨Circle.asPerm Circle.R Circle.valid.2.2,Circle.valid.2.2.2⟩

def branch (s t : Bool) : Drawing Patch50.G.edge :=
  if s then if t then minus else plus else root
def weight (s t : Bool) : ℂ :=
  if s then if t then -unitV else unitV else if t then 0 else 1

theorem local_expansion (s : Bool) (x : Circle.State) :
    localKet s x = ∑ t, weight s t * Bonds.bond (branch s t).val x := by
  cases s <;> simp [localKet,weight,branch,root,plus,minus,Circle.draw]
  ring

theorem bond_stack (p : Fin h → Perm Circle.Site) (x : State h) :
    Bonds.bond (stack p) x = ∏ j, Bonds.bond (p j) (slice x j) := by
  simp only [Bonds.bond,Quantum.tailKet,Quantum.power,Quantum.tens,Fintype.prod_prod_type]
  rfl

theorem stack_expansion (s : Label h) :
    code s = ∑ t : Label h, (∏ j, weight (s j) (t j)) •
      Bonds.bond (stack fun j => (branch (s j) (t j)).val) := by
  funext x
  simp only [code,local_expansion,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bond_stack,
    ← prod_mul_distrib]
  exact Fintype.prod_sum fun j t => weight (s j) t * Bonds.bond (branch (s j) t).val (slice x j)

section
variable {I : Type*} [Fintype I] {G : I → I → Prop}

theorem single_bond (P : Drawing G) :
    Support.synthesize (E := G) (Pi.single P 1) = Bonds.bond P.val := by
  funext x
  rw [Support.synthesize,sum_eq_single_of_mem P (mem_univ _)]
  · simp
  · intro Q _ n
    simp [n]

theorem bond_mem [DecidableEq I] {p : Perm I} (m : Allowed G p) :
    Bonds.bond p ∈ Support.span (Support.graph G) univ :=
  Support.physical_iff.mpr ⟨_,single_bond ⟨p,m⟩⟩

end

theorem code_inside (s : Label h) :
    code s ∈ Support.span (Support.graph (inside h)) univ := by
  rw [stack_expansion]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (bond_mem (stack_inside fun j => (branch (s j) (t j)).property))

theorem code_mem (s : Label h) : code s ∈ Support.span (Support.graph (edge h)) univ := by
  rw [stack_expansion]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (bond_mem (stack_allowed fun j => (branch (s j) (t j)).property))

theorem code_singlet (s : Label h) : Support.Invariant (code s) :=
  Support.member_invariant (code_mem s)

assert_kernel_only bond_stack
assert_kernel_only stack_expansion
assert_kernel_only code_inside
assert_kernel_only code_mem
assert_kernel_only code_singlet
end
end TetraStereo.Clar.Torus
