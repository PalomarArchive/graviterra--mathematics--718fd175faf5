module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenFactor

@[expose] public section

/-! # Tensorization of independent hexagon and dimer outcomes -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Z → Bra}

theorem Layout.total {M : Type*} [CommSemiring M]
    (T : Fin n → (Site → Z) → M) (U : J → (Bool → Z) → M) :
    (∑ z : Sites I → Z, (∏ k, T k ((l.groups z).1 k)) * (∏ j, U j ((l.groups z).2 j))) =
    (∏ k, ∑ y, T k y) * (∏ j, ∑ x, U j x) := by
  let g (p : (Fin n → Site → Z) × (J → Bool → Z)) :=
    (∏ k, T k (p.1 k)) * (∏ j, U j (p.2 j))
  apply (Equiv.sum_comp l.groups g).trans
  simp only [g,Fintype.sum_prod_type,Fintype.prod_sum,sum_mul,mul_sum]
  exact sum_comm

omit [Fintype I] [Fintype J] in
theorem Layout.head_frame (f : ∀ i, Frame (F i)) (k i) : Frame ((l.groups F).1 k i) :=
  f (l.sites (.inl (k,i)))

omit [Fintype I] [Fintype J] in
theorem Layout.tail_frame (f : ∀ i, Frame (F i)) (j b) : Frame ((l.groups F).2 j b) :=
  f (l.sites (.inr (j,b)))

theorem Layout.pair (f : ∀ i, Frame (F i)) (b c : Bool) :
    (∑ z, conj (observed (gauge F) (l.branch b) z) * observed (gauge F) (l.branch c) z) =
      ∏ k, ∑ z, conj (block ((l.groups F).1 k) b z) * block ((l.groups F).1 k) c z := by
  let T := fun k z => conj (block ((l.groups F).1 k) b z) * block ((l.groups F).1 k) c z
  let U := fun j z => conj (residue ((l.groups F).2 j) z) * residue ((l.groups F).2 j) z
  have r (j) : ∑ z, U j z = 1 := residue_unit (l.tail_frame f j)
  have p := l.total T U
  simp only [r,prod_const_one,mul_one] at p
  apply Eq.trans _ p
  refine sum_congr rfl fun z _ => ?_
  simp only [l.factor,map_mul,map_prod,T,U,prod_mul_distrib]
  ring

assert_kernel_only Layout.total
assert_kernel_only Layout.pair

end
end TetraStereo.Clar.Hidden
