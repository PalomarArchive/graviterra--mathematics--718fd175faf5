module

public import TetraStereo.Combinatorics.UniversalMolClarLattice

@[expose] public section

/-! # Three extra cells on the triangular lattice

For at least two right sites, the union of their incident faces has
at least three more elements than the set of sites. In two distinct
columns use each column's southernmost site and a global westernmost
site. With one column exchange the coordinates.
-/
namespace TetraStereo.Clar.Hex
open Finset _root_.TetraStereo.Clar.Dual
open scoped Classical
noncomputable section

theorem columns {U V : Finset Point}
    (rich : ∀ p ∈ U, p ∈ V ∧ west p ∈ V ∧ south p ∈ V)
    {a b : Point} (ha : a ∈ U) (hb : b ∈ U) (ne : a.1 ≠ b.1) :
    U.card + 3 ≤ V.card := by
  have low (p : Point) (hp : p ∈ U) : ∃ q ∈ U, q.1 = p.1 ∧ south q ∉ U := by
    obtain ⟨q,hq,m⟩ := (U.filter fun r => r.1 = p.1).exists_min_image Prod.snd
      ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    exact ⟨q,hq,eq,fun h => by
      have e := m _ (mem_filter.mpr ⟨h,eq⟩)
      simp [south] at e⟩
  obtain ⟨p,hp,ep,sp⟩ := low _ ha
  obtain ⟨q,hq,eq,sq⟩ := low _ hb
  obtain ⟨r,hr,m⟩ := U.exists_min_image Prod.fst ⟨a,ha⟩
  have wr : west r ∉ U := fun h => by have e := m _ h; simp [west] at e
  have n (t : Point) (ht : t ∈ U) : west r ≠ south t := by
    intro h
    have e := congrArg Prod.fst h
    have := m _ ht
    simp only [west,south] at e
    omega
  have d : south p ≠ south q := fun e =>
    ne (ep.symm.trans ((congrArg Prod.fst e).trans eq))
  have h₁ : south q ∉ insert (south p) U := by simp [sq,d.symm]
  have h₂ : west r ∉ insert (south q) (insert (south p) U) := by simp [wr,n p hp,n q hq]
  have sub : insert (west r) (insert (south q) (insert (south p) U)) ⊆ V :=
    insert_subset (rich _ hr).2.1 (insert_subset (rich _ hq).2.2
      (insert_subset (rich _ hp).2.2 fun _ hx => (rich _ hx).1))
  simpa only [card_insert_of_notMem h₂,card_insert_of_notMem h₁,
    card_insert_of_notMem sp] using card_le_card sub

theorem spread {U V : Finset Point}
    (rich : ∀ p ∈ U, p ∈ V ∧ west p ∈ V ∧ south p ∈ V) (many : 1 < U.card) :
    U.card + 3 ≤ V.card := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  by_cases h : a.1 = b.1
  · have eq : a.2 ≠ b.2 := fun e => ne (Prod.ext h e)
    have sw (p : Point) (hp : p ∈ U.image Prod.swap) :
        p ∈ V.image Prod.swap ∧ west p ∈ V.image Prod.swap ∧ south p ∈ V.image Prod.swap := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨x,y,z⟩ := rich _ hq
      exact ⟨mem_image_of_mem _ x,mem_image_of_mem _ z,mem_image_of_mem _ y⟩
    have t := columns sw (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) eq
    simpa only [card_image_of_injective _ Prod.swap_injective] using t
  · exact columns rich ha hb h

variable {I : Type*} {E : I → I → Prop} {B : Finset Point} {a : Chart E}

def Local (a : Chart E) (S : Finset (Face B)) (r : I) :=
  face B (a.R r) ∈ S ∧ face B (west (a.R r)) ∈ S ∧ face B (south (a.R r)) ∈ S

theorem room {S : Finset (Face B)} (inner : none ∉ S)
    (U : Finset I) (many : 1 < U.card) (all : ∀ r ∈ U, Local a S r) :
    U.card + 3 ≤ S.card := by
  let point : Face B → Point := fun f => f.elim (0,0) Subtype.val
  have sub (p : Point) (hp : face B p ∈ S) : p ∈ S.image point := by
    refine mem_image.mpr ⟨face B p,hp,?_⟩
    by_cases h : p ∈ B
    · simp [point,face,h]
    · exact (inner (by simpa [face,h] using hp)).elim
  have r (p : Point) (hp : p ∈ U.image a.R) :
      p ∈ S.image point ∧ west p ∈ S.image point ∧ south p ∈ S.image point := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨x,y,z⟩ := all _ hj
    exact ⟨sub _ x,sub _ y,sub _ z⟩
  rw [← card_image_of_injective U a.ri] at *
  exact (spread r many).trans card_image_le

def PairIn (D : Net (Edge E) (Face B)) (S : Finset (Face B)) (e : Edge E) :=
  D.s e ∈ S ∧ D.t e ∈ S

theorem pair_local {S : Finset (Face B)} (e : Edge E)
    (inS : Local a S (R e)) : PairIn (net a B) S e := by
  obtain ⟨x,y,z⟩ := inS
  have h := around (a.near (R e) (L e) e.property)
  rcases h with h|h|h <;> simp [PairIn,net,h,x,y,z]

/-- Any two incident edges have a common dual endpoint. -/
theorem touch_star (e d : Edge E) (s : R e = R d ∨ L e = L d)
    {S : Finset (Face B)} (he : PairIn (net a B) S e) :
    (net a B).s d ∈ S ∨ (net a B).t d ∈ S := by
  have u := a.near (R e) (L e) e.property
  have v := a.near (R d) (L d) d.property
  rcases s with s|s
  · rcases around u with u|u|u <;> rcases around v with v|v|v <;>
      simp only [PairIn,net,u,v,s,start₀,start₁,start₂,finish₀,finish₁,finish₂] at he ⊢ <;>
      exact (by first | exact .inl he.1 | exact .inl he.2 | exact .inr he.1)
  · have shapes (l r : Point) (h : Neighbor l r) :
        (start r l = west l ∧ finish r l = south l) ∨
        (start r l = south (west l) ∧ finish r l = west l) ∨
        (start r l = south l ∧ finish r l = south (west l)) := by
      rcases around h with rfl|rfl|rfl <;> simp [← ws]
    rcases shapes _ _ u with ⟨u,u'⟩|⟨u,u'⟩|⟨u,u'⟩ <;>
      rcases shapes _ _ v with ⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩ <;>
      simp only [PairIn,net,u,u',v,v'] at he ⊢ <;> rw [s] at he <;>
      exact (by first | exact .inl he.1 | exact .inl he.2 | exact .inr he.1)

variable [Fintype I]

theorem full_row (G : Solid a B) {S : Finset (Face B)} (inner : none ∉ S)
    (e : Edge E) (inS : PairIn (net a B) S e)
    (ok : ∀ d, R d = R e → ((net a B).s d ∈ S ↔ (net a B).t d ∈ S)) :
    Local a S (R e) := by
  have eq (l : Point) (h : Neighbor l (a.R (R e))) :
      (face B (start (a.R (R e)) l) ∈ S ↔ face B (finish (a.R (R e)) l) ∈ S) := by
    by_cases mem : start (a.R (R e)) l ∈ B ∨ finish (a.R (R e)) l ∈ B
    · obtain ⟨d,er,el⟩ := (G.cells _ _ h).mp mem
      simpa only [net,er,el] using ok d (a.ri er)
    · push Not at mem
      simp [face,mem.1,mem.2,inner]
  have m := eq (north (a.R (R e))) (.inr (.inr ⟨rfl,rfl⟩))
  have n := eq (east (a.R (R e))) (.inr (.inl ⟨rfl,rfl⟩))
  simp only [start₂,finish₂,start₁,finish₁] at m n
  have first := inS.1
  rcases around (a.near (R e) (L e) e.property) with h|h|h <;>
    simp only [Local,net,h,start₀,start₁,start₂,← m,n] at first ⊢ <;>
    exact ⟨first,first,first⟩

assert_kernel_only spread
assert_kernel_only room
assert_kernel_only full_row
end
end TetraStereo.Clar.Hex
