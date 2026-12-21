module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueDouble

@[expose] public section

/-! # A varying corner with a frozen eastern half-plane

The Pauli readout has zeros. Later we will toggle the outcome at
an entire strip of sites beyond this corner to keep those zeros fixed.
-/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I}

abbrev Changes (S : Finset (Double E)) := Varies count S

structure Front (c : Chart E) (S : Finset (Double E)) (v u a b : I) : Prop
    extends Corner (Changes S) v u a b where
  moves : Changes S v b
  base : c.L a = c.R v
  top : c.L b = north (c.R v)
  right : ∀ i j, Changes S i j → (c.R i).1 ≤ (c.R v).1
  left : ∀ i j, Changes S i j → (c.L j).1 ≤ (c.R v).1

theorem Front.across (k : Front c S v u a b) :
    Stripe.tag c a ≠ Stripe.tag c b := by
  simp only [Stripe.tag,ne_eq,decide_eq_decide,k.base,k.top,north]
  omega

variable [Fintype I]

theorem front (c : Chart E) (big : 1 < S.card) : ∃ v u a b, Front c S v u a b := by
  obtain ⟨d,hd,e,he,ne⟩ := one_lt_card.mp big
  obtain ⟨i,h⟩ := Function.ne_iff.mp (count_injective.ne ne)
  obtain ⟨j,n⟩ := Function.ne_iff.mp h
  let A := univ.filter fun i => ∃ j, Changes S i j
  have mem {p q} (k : Changes S p q) : p ∈ A :=
    mem_filter.mpr ⟨mem_univ _,q,k⟩
  obtain ⟨t,ht,mt⟩ := A.exists_max_image (fun i => (c.R i).1)
    ⟨i,mem (q := j) ⟨d,hd,e,he,n⟩⟩
  let T := A.filter fun i => (c.R i).1 = (c.R t).1
  obtain ⟨v,hv,mv⟩ := T.exists_max_image (fun i => (c.R i).2)
    ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨av,ax⟩ := mem_filter.mp hv
  have rx (p q) (k : Changes S p q) := (mt p (mem k)).trans ax.ge
  have ry (p q) (k : Changes S p q) (z : (c.R p).1 = (c.R v).1) :=
    mv p (mem_filter.mpr ⟨mem k,z.trans ax⟩)
  have edge {p q} (k : Changes S p q) := c.near p q (k.edge balanced.valid)
  have lx (p q) (k : Changes S p q) : (c.L q).1 ≤ (c.R v).1 := by
    obtain ⟨r,nr,g⟩ := k.col balanced
    have h₁ := edge k
    have h₂ := edge g
    have b₁ := rx _ _ k
    have b₂ := rx _ _ g
    unfold Neighbor at h₁ h₂
    by_contra bad
    exact nr (c.ri (Prod.ext (by omega) (by omega)))
  have place {l} (k : Changes S v l) : c.L l = c.R v ∨ c.L l = north (c.R v) := by
    rcases around (edge k) with a|a|a
    · exact .inl a
    · have t := lx _ _ k
      rw [a] at t
      simp [east] at t
    exact .inr a
  obtain ⟨l,hl⟩ := (mem_filter.mp av).2
  obtain ⟨q,nq,hq⟩ := hl.row balanced
  have ordered : ∃ a b, c.L a = c.R v ∧ c.L b = north (c.R v) ∧ Changes S v b := by
    rcases place hl with a|a <;> rcases place hq with b|b
    · exact (nq (c.li (b.trans a.symm))).elim
    · exact ⟨l,q,a,b,hq⟩
    · exact ⟨q,l,b,a,hl⟩
    exact (nq (c.li (b.trans a.symm))).elim
  obtain ⟨a,b,pa,pb,hb⟩ := ordered
  have westward {p} (g : Changes S p b) (f : p ≠ v) : c.R p = west (c.L b) := by
    rcases behind (edge g) with z|z|z
    · rw [pb] at z
      have l := ry p b g (by rw [z]; rfl)
      rw [z] at l
      simp [north] at l
    · exact z
    rw [pb,sn] at z
    exact (f (c.ri z)).elim
  obtain ⟨u,nu,hu⟩ := hb.col balanced
  refine ⟨v,u,a,b,⟨⟨Ne.symm nu,?_,?_,?_⟩,hb,pa,pb,rx,lx⟩⟩
  · intro e
    have q := pa.symm.trans ((congrArg c.L e).trans pb)
    have := congrArg Prod.snd q
    simp [north] at this
  · intro l g
    exact (place g).imp (fun z => c.li (z.trans pa.symm)) (fun z => c.li (z.trans pb.symm))
  intro p g
  exact or_iff_not_imp_left.mpr fun f => c.ri ((westward g f).trans (westward hu nu).symm)

assert_kernel_only front
end
end TetraStereo.Clar.Twin
