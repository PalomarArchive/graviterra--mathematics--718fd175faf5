module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSharp

@[expose] public section

/-! # Sample costs for both unrestricted Pauli alphabets -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)} {r : Bool}

structure CoinCost (r : Bool) (n k : ℕ) (x y : Result) : Prop where
  first : 1/24 ≤ branchMass r n * x.copies
  second : 1/24 ≤ branchMass r n * y.copies
  geometric : 1 - Real.sqrt (8/9) ≤ branchMass r n * geom x.copies y.copies
  average : 1 - Real.sqrt (8/9) ≤ branchMass r n * ((x.copies+y.copies)/2)
  cap : 1 - Real.sqrt (8/9) ≤ branchMass r n * k
  exact_cap : (1-branchMass r n)^k ≤ Real.sqrt (8/9)

theorem Sharp.necessary (e : Sharp E n v w)
    (p : Plan E (paletteMode r) v w k x y) (s : 2/3 ≤ success x y) :
    CoinCost r n k x y := by
  have a := e.first.2.2.1
  have b := e.second.2.2.1
  have m := (branchMass_pos r n).le
  have t := p.both a b (e.best r) s
  have d := p.common a b m (branchMass_le r n) (e.best r)
  have g := d.limits s
  have u := g.2.trans (mul_le_mul_of_nonneg_left (geom_le d.left.paid d.right.paid) m)
  exact ⟨t.1,t.2,g.2,u,u.trans (mul_le_mul_of_nonneg_left
    (by linarith [d.left.budget,d.right.budget]) m),g.1⟩

theorem Sharp.binary_cost (e : Sharp E n v w) (p : Plan E .binary v w k x y)
    (s : 2/3 ≤ success x y) : CoinCost true n k x y := e.necessary p s

theorem Sharp.xyz_cost (e : Sharp E n v w) (p : Plan E .xyz v w k x y)
    (s : 2/3 ≤ success x y) : CoinCost false n k x y := e.necessary p s

theorem Sharp.binary_suffices (e : Sharp E n v w) :
    ∃ W, Permit E .binary W ∧
      ∀ k : ℕ, 1/2 ≤ k * branchMass true n → Enough W v w k := by
  simpa only [capture,ite_true,one_mul] using! e.suffices true

theorem Sharp.xyz_suffices (e : Sharp E n v w) :
    ∃ W, Permit E .xyz W ∧
      ∀ k : ℕ, 2 ≤ k * branchMass false n → Enough W v w k := by
  obtain ⟨W,p,h⟩ := e.suffices false
  refine ⟨W,p,fun k t => h k ?_⟩
  norm_num [capture]
  linarith only [t]

assert_kernel_only Sharp.binary_cost
assert_kernel_only Sharp.xyz_cost
assert_kernel_only Sharp.binary_suffices
assert_kernel_only Sharp.xyz_suffices

end
end TetraStereo.Clar.Hidden
