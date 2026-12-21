module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchOrtho

@[expose] public section

/-! # Normalizing a two- or three-site parallel prefix -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {u : Rays} {A : Mask} {i j k : Site}

theorem Ortho.xyz {x y z : Dir} (h : Ortho x y z) :
    coords x y z x = vx ∧ coords x y z y = vy ∧ coords x y z z = vz := by
  simp only [coords,vx,vy,vz,h.xx,h.yy,h.zz,h.xy,h.xz,h.yz,
    symm y x,symm z x,symm z y,and_self]

theorem Equal.pair (h : Equal A u) (a : i ∈ A) (b : j ∈ A) (p : i ≠ j) :
    ∃ v, Equal A v ∧ v i = vx ∧ v j = vy := by
  have e := complete_axes (h.unit i) (h.unit j) (h.perp a b p)
  exact ⟨coords (u i) (u j) (normal (u i) (u j)) ∘ u,
    h.same (fun _ _ => (e.dot _ _).symm),e.xyz.1,e.xyz.2.1⟩

theorem Equal.triple (h : Equal A u) (a : i ∈ A) (b : j ∈ A) (c : k ∈ A)
    (p : i ≠ j) (q : i ≠ k) (r : j ≠ k) :
    ∃ v, Equal A v ∧ v i = vx ∧ v j = vy ∧ v k = vz := by
  have e : Ortho (u i) (u j) (u k) :=
    ⟨h.unit i,h.unit j,h.unit k,h.perp a b p,h.perp a c q,h.perp b c r⟩
  exact ⟨coords (u i) (u j) (u k) ∘ u,h.same (fun _ _ => (e.dot _ _).symm),e.xyz⟩

theorem Equal.size (h : Equal A u) : A.card ≤ 3 := by
  by_contra! e
  obtain ⟨i,j,k,l,a,b,c,d,p,q,r,s,t,w⟩ := three_lt_card_iff.mp e
  obtain ⟨v,hv,x,y,z⟩ := h.triple a b c p q s
  have e₁ := hv.perp a d r
  have e₂ := hv.perp b d t
  have e₃ := hv.perp c d w
  simp only [x,y,z,vx,vy,vz,inner,one_mul,zero_mul,add_zero,zero_add] at e₁ e₂ e₃
  have e₄ := hv.unit l
  simp [inner,e₁,e₂,e₃] at e₄

theorem empty_false (h : Equal ∅ u) : False := by
  have e : Equal univ u := ⟨h.unit,fun T _ => h.zero _ (.inr (empty_subset T))⟩
  simpa only [card_univ,site_card,show ¬((6:ℕ) ≤ 3) from by decide] using e.size

assert_kernel_only Equal.triple
assert_kernel_only Equal.size

end
end TetraStereo.Clar.Affinity.Batch
