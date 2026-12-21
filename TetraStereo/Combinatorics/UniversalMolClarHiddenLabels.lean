module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenLayout

@[expose] public section

/-! # Reindexing spin outcomes by hexagons and residual dimers -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop}

def partition (n : ℕ) (J : Type*) :
    (Fin n × Site) ⊕ (J × Bool) ≃ Sites ((Fin n × Tri) ⊕ J) where
  toFun
    | .inl (k,.inl i) => .inl (.inl (k,i))
    | .inl (k,.inr i) => .inr (.inl (k,i))
    | .inr (j,false) => .inl (.inr j)
    | .inr (j,true) => .inr (.inr j)
  invFun
    | .inl (.inl (k,i)) => .inl (k,.inl i)
    | .inr (.inl (k,i)) => .inl (k,.inr i)
    | .inl (.inr j) => .inr (j,false)
    | .inr (.inr j) => .inr (j,true)
  left_inv := by rintro (⟨k,i|i⟩|⟨j,_|_⟩) <;> rfl
  right_inv := by rintro ((⟨k,i⟩|j)|(⟨k,i⟩|j)) <;> rfl

def Layout.sites (l : Layout I J n) : (Fin n × Site) ⊕ (J × Bool) ≃ Sites I :=
  (partition n J).trans (Equiv.sumCongr l.L l.R)

def Layout.groups (l : Layout I J n) {Z : Type*} :
    (Sites I → Z) ≃ (Fin n → Site → Z) × (J → Bool → Z) :=
  (Equiv.arrowCongr l.sites.symm (Equiv.refl Z)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.curry _ _ _)))

variable {Z : Type*} (l : Layout I J n)

theorem Layout.head_eq (z : Sites I → Z) (k i) :
    (l.groups z).1 k i = z (l.sites (.inl (k,i))) := rfl

theorem Layout.rest_eq (z : Sites I → Z) (j b) :
    (l.groups z).2 j b = z (l.sites (.inr (j,b))) := rfl

include l in
theorem Layout.size [Fintype I] [Fintype J] :
    Fintype.card I = n * 3 + Fintype.card J := by
  rw [←Fintype.card_congr l.R]
  simp [Tri]

assert_kernel_only Layout.head_eq

end
end TetraStereo.Clar.Hidden
