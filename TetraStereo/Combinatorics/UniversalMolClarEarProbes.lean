module

public import TetraStereo.Combinatorics.UniversalMolClarEarPieces

@[expose] public section

/-! # Transferring a pointwise relation through a fused hexagon -/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching MvPolynomial Finset
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {u v : I}
  {f g : Poly (Sites (More I))} {p q r s : Poly (Sites I)}

def Test (R : ℂ → ℂ → Prop) (p q : Poly (Sites I)) :=
  ∀ z : Bits I, R (eval (pt z) p) (eval (pt z) q)

def graft (p : Poly (Sites I)) := short I * raiseP p

theorem graft_ne (n : p ≠ 0) : graft p ≠ 0 := by
  apply mul_ne_zero short_ne
  exact fun e => n (raise_inj (by rw [map_zero,e]))

theorem graft_test {R : ℂ → ℂ → Prop} (h : Test R p q)
    (sc : ∀ c x y, R x y → R (c*x) (c*y)) : Test R (graft p) (graft q) := by
  intro z
  simp only [graft,raiseP,map_mul,eval_rename]
  exact sc _ _ _ (h (z ∘ into))

variable [Fintype I]

theorem Pieces.seen (a : Pieces E u v f p q) (b : Pieces E u v g r s)
    {R : ℂ → ℂ → Prop} (h : Test R f g) (z : R 0 0) :
    Test R p r ∧ Test R q s ∧ Test R (p+q) (r+s) := by
  have t : Test R p r := fun x => by rw [← a.first,← b.first];exact h _
  refine ⟨t,fun x => ?_,fun x => ?_⟩
  · by_cases e : x (.inr u) = x (.inl v)
    · rw [← a.second x e,← b.second x e];exact h _
    rw [a.vanish x e,b.vanish x e];exact z
  · rw [map_add,map_add]
    by_cases e : x (.inr u) = x (.inl v)
    · rw [← a.together x e,← b.together x e];exact h _
    rw [a.vanish x e,b.vanish x e,add_zero,add_zero];exact t _

theorem graft_mem (u v : I) (h : BondSpace E p) : BondSpace (extend E u v) (graft p) := by
  unfold BondSpace at h
  induction h with
  | zero => simp [graft];exact .zero
  | atom k =>
    obtain ⟨P,hp,rfl⟩ := k
    let Q : Perm (More I) := P.sumCongr (Equiv.refl _)
    refine .atom ⟨Q,?_,?_⟩
    · rintro (i|t)
      · exact hp i
      cases t <;> simp [Q,extend]
    · simp only [graft,dimer,map_prod,raise_bond,Fintype.prod_sum_type,Fintype.prod_bool,
        short,Q,sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_apply]
      ring
  | add _ _ m n =>
    rw [graft,map_add,mul_add]
    exact .add m n
  | scale c _ ih =>
    rw [graft,raiseP,map_mul,rename_C,mul_left_comm]
    exact .scale _ ih

assert_kernel_only Pieces.seen
assert_kernel_only graft_mem
end
end TetraStereo.Clar.Ear
