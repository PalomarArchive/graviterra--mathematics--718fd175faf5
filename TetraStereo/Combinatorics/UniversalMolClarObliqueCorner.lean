module

public import TetraStereo.Combinatorics.UniversalMolClarStripeFlow

@[expose] public section

/-! # A corner of the variable edges

Only the edges whose multiplicities vary matter. Equal row and column
totals rule out leaves. On the honeycomb the last varying right site
and its northern neighbor each have exactly two varying edges.
-/
namespace TetraStereo.Clar.Oblique
open Finset Hex
open scoped Classical
noncomputable section
variable {I D : Type*} [Fintype I] {E : I → I → Prop}
  {m : D → I → I → ℕ} {S : Finset D} {i j : I}

structure Margins (E : I → I → Prop) (m : D → I → I → ℕ) : Prop where
  row : ∀ d e i, ∑ j, m d i j = ∑ j, m e i j
  col : ∀ d e j, ∑ i, m d i j = ∑ i, m e i j
  valid : ∀ d i j, m d i j ≠ 0 → E i j
  distinct : Function.Injective m

def Varies (m : D → I → I → ℕ) (S : Finset D) (i j : I) :=
  ∃ d ∈ S, ∃ e ∈ S, m d i j ≠ m e i j

structure Corner (V : I → I → Prop) (v u a b : I) : Prop where
  vu : v ≠ u
  ab : a ≠ b
  row : ∀ j, V v j → j = a ∨ j = b
  col : ∀ i, V i b → i = v ∨ i = u

omit [Fintype I] in
theorem Varies.edge (h : Varies m S i j) (valid : ∀ d i j, m d i j ≠ 0 → E i j) : E i j := by
  obtain ⟨d,_,e,_,t⟩ := h
  by_cases k : m d i j = 0
  · exact valid e _ _ (fun g => t (k.trans g.symm))
  exact valid d _ _ k

theorem another {f g : I → ℕ} (eq : ∑ j, f j = ∑ j, g j)
    (h : f i ≠ g i) : ∃ j, j ≠ i ∧ f j ≠ g j := by
  by_contra! bad
  have aux : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j :=
    sum_congr rfl fun j hj => bad _ (mem_erase.mp hj).1
  rw [← add_sum_erase _ f (mem_univ i),← add_sum_erase _ g (mem_univ i),aux] at eq
  exact h (Nat.add_right_cancel eq)

theorem Varies.row (h : Varies m S i j) (r : Margins E m) :
    ∃ k, k ≠ j ∧ Varies m S i k := by
  obtain ⟨d,hd,e,he,t⟩ := h
  obtain ⟨k,n,q⟩ := another (r.row d e i) t
  exact ⟨k,n,d,hd,e,he,q⟩

theorem Varies.col (h : Varies m S i j) (r : Margins E m) :
    ∃ k, k ≠ i ∧ Varies m S k j := by
  obtain ⟨d,hd,e,he,t⟩ := h
  obtain ⟨k,n,q⟩ := another (r.col d e j) t
  exact ⟨k,n,d,hd,e,he,q⟩

theorem boundary (c : Chart E) (r : Margins E m) (big : 1 < S.card) :
    ∃ v u a b, Corner (Varies m S) v u a b ∧ Varies m S v b ∧
      Stripe.tag c a ≠ Stripe.tag c b ∧ c.R u = west (north (c.R v)) ∧
      c.L a = c.R v ∧ c.L b = north (c.R v) ∧
      (∀ p q, Varies m S p q → (c.R p).1 ≤ (c.R v).1) := by
  obtain ⟨d,hd,e,he,ne⟩ := one_lt_card.mp big
  obtain ⟨i,h⟩ := Function.ne_iff.mp (r.distinct.ne ne)
  obtain ⟨j,n⟩ := Function.ne_iff.mp h
  let A := univ.filter fun i => ∃ j, Varies m S i j
  have mem {p q} (k : Varies m S p q) : p ∈ A :=
    mem_filter.mpr ⟨mem_univ _,q,k⟩
  obtain ⟨t,ht,mt⟩ := A.exists_max_image (fun i => (c.R i).1)
    ⟨i,mem (q := j) ⟨d,hd,e,he,n⟩⟩
  let T := A.filter fun i => (c.R i).1 = (c.R t).1
  obtain ⟨v,hv,mv⟩ := T.exists_max_image (fun i => (c.R i).2)
    ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨av,ax⟩ := mem_filter.mp hv
  have before {p q} (k : Varies m S p q) :
      (c.R p).1 ≤ (c.R v).1 ∧ ((c.R p).1 = (c.R v).1 → (c.R p).2 ≤ (c.R v).2) :=
    ⟨(mt p (mem k)).trans ax.ge,fun e => mv p (mem_filter.mpr ⟨mem k,e.trans ax⟩)⟩
  have place {l} (k : Varies m S v l) : c.L l = c.R v ∨ c.L l = north (c.R v) := by
    rcases around (c.near v l (k.edge r.valid)) with a|a|a
    · exact .inl a
    · obtain ⟨p,f,g⟩ := k.col r
      have m₁ := (before g).1
      have m₂ := c.near p l (g.edge r.valid)
      rw [a] at m₂
      unfold Neighbor east at m₂
      exact (f (c.ri (Prod.ext (by omega) (by omega)))).elim
    exact .inr a
  obtain ⟨l,hl⟩ := (mem_filter.mp av).2
  obtain ⟨q,nq,hq⟩ := hl.row r
  have ordered : ∃ a b, Varies m S v a ∧ Varies m S v b ∧
      c.L a = c.R v ∧ c.L b = north (c.R v) := by
    rcases place hl with a|a <;> rcases place hq with b|b
    · exact (nq (c.li (b.trans a.symm))).elim
    · exact ⟨l,q,hl,hq,a,b⟩
    · exact ⟨q,l,hq,hl,b,a⟩
    exact (nq (c.li (b.trans a.symm))).elim
  obtain ⟨a,b,ha,hb,pa,pb⟩ := ordered
  have tags : Stripe.tag c a ≠ Stripe.tag c b := by
    rw [Ne,Stripe.tag_eq c v (ha.edge r.valid) (hb.edge r.valid),pa,pb]
    simp [north]
  have left {p} (hp : Varies m S p b) (f : p ≠ v) : c.R p = west (c.L b) := by
    have k := before hp
    rcases behind (c.near p b (hp.edge r.valid)) with z|z|z
    · rw [pb] at z
      rw [z] at k
      simp [north] at k
    · exact z
    rw [pb,sn] at z
    exact (f (c.ri z)).elim
  obtain ⟨u,nu,hu⟩ := hb.col r
  refine ⟨v,u,a,b,⟨Ne.symm nu,fun e => tags (congrArg _ e),?_,?_⟩,hb,tags,(left hu nu).trans (congrArg west pb),pa,pb,fun _ _ h => (before h).1⟩
  · intro l hl
    exact (place hl).imp (fun z => c.li (z.trans pa.symm)) (fun z => c.li (z.trans pb.symm))
  intro p hp
  exact or_iff_not_imp_left.mpr fun f => c.ri ((left hp f).trans (left hu nu).symm)

theorem coordinates (c : Chart E) (r : Margins E m) (big : 1 < S.card) :
    ∃ v u a b, Corner (Varies m S) v u a b ∧ Varies m S v b ∧
      Stripe.tag c a ≠ Stripe.tag c b ∧ c.R u = west (north (c.R v)) ∧
      c.L a = c.R v ∧ c.L b = north (c.R v) := by
  obtain ⟨v,u,a,b,k,g,j,t,p,q,_⟩ := boundary c r big
  exact ⟨v,u,a,b,k,g,j,t,p,q⟩

theorem corner_position (c : Chart E) (r : Margins E m) (big : 1 < S.card) :
    ∃ v u a b, Corner (Varies m S) v u a b ∧ Varies m S v b ∧
      Stripe.tag c a ≠ Stripe.tag c b ∧ c.R u = west (north (c.R v)) := by
  obtain ⟨v,u,a,b,k,j,t,h,_⟩ := coordinates c r big
  exact ⟨v,u,a,b,k,j,t,h⟩

theorem corner (c : Chart E) (r : Margins E m) (big : 1 < S.card) :
    ∃ v u a b, Corner (Varies m S) v u a b ∧ Varies m S v b ∧
      Stripe.tag c a ≠ Stripe.tag c b := by
  obtain ⟨v,u,a,b,k,j,t,_⟩ := corner_position c r big
  exact ⟨v,u,a,b,k,j,t⟩

assert_kernel_only boundary
assert_kernel_only coordinates
assert_kernel_only corner_position
assert_kernel_only corner
end
end TetraStereo.Clar.Oblique
