module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenGaussian

@[expose] public section

/-! # A color potential gives the same phase parity at every sextet flip -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop}

/-- Equal-axis indicators are a signed difference of vertex potentials. -/
def Potential (E : I → I → Prop) (C : Sites I → Tri) : Prop :=
  ∃ r t : I → ℤ, ∀ i j, E i j → (agree (C (.inr i)) (C (.inl j)) : ℤ) = t j - r i

theorem painted (c : Chart E) : Potential E (XYZ.shade c) := by
  refine ⟨fun i => (c.R i).2,fun j => (c.L j).2,?_⟩
  intro i j h
  change (agree (XYZ.right c i) (XYZ.left c j) : ℤ) = _
  simp only [agree,XYZ.colors (c := c) h]
  rcases Hex.around (c.near i j h) with s|s|s <;>
    simp [s,Hex.north,Hex.east,Prod.ext_iff]

theorem right_potential (a : Bits I) (h : sameRight a) :
    Potential E (fun i => colorOf (a i)) := by
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨fun _ => 0,fun _ => 0,fun i => (e.false i).elim⟩
  | inr e =>
    obtain ⟨x⟩ := e
    refine ⟨fun _ => 0,fun j => agree (colorOf (a (.inr x))) (colorOf (a (.inl j))),?_⟩
    intro i j _
    simp only [h i x,sub_zero]

theorem Layout.balance {C : Sites I → Tri} {l : Layout I J n}
    (v : l.Valid E) (p : Potential E C) (k : Fin n) :
    hits ((l.groups C).1 k) false = hits ((l.groups C).1 k) true := by
  obtain ⟨r,t,e⟩ := p
  have d (s : Bool) : (hits ((l.groups C).1 k) s : ℤ) =
      (∑ j : Tri, t (l.L (.inl (k,j)))) - (∑ i : Tri, r (l.R (.inl (k,i)))) := by
    have eq (i : Tri) : E (l.R (.inl (k,i))) (l.L (.inl (k,step s i))) := by
      have a := v (fun _ => s) (l.R (.inl (k,i)))
      rw [Layout.face] at a
      exact a
    rw [hits,Nat.cast_sum]
    change (∑ i : Tri, (agree (C (.inr (l.R (.inl (k,i)))))
      (C (.inl (l.L (.inl (k,step s i))))) : ℤ)) = _
    simp only [fun i => e _ _ (eq i),sum_sub_distrib]
    exact congrArg (· - _) (Equiv.sum_comp (step s) (fun j => t (l.L (.inl (k,j)))))
  exact_mod_cast (d false).trans (d true).symm

assert_kernel_only painted
assert_kernel_only Layout.balance

end
end TetraStereo.Clar.Hidden
