module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Exact stabilizer counts determine a finite action, orbit by orbit

A partial pairing is the graph of a bijection between two invariant
subsets. Each of its pairs has equal stabilizers. If an unmatched
point remains, equal counts supply an unmatched partner with precisely
the same stabilizer. Its whole diagonal orbit extends the pairing.
There is no transitivity assumption and the group may be infinite.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint

variable {I G : Type} [Group G]

private structure Pairing (p q : G →* Equiv.Perm I) (s : Finset (I × I)) : Prop where
  unique : ∀ {x y u v}, (x,y) ∈ s → (u,v) ∈ s → (x = u ↔ y = v)
  stable : ∀ {x y}, (x,y) ∈ s → ∀ g, (p g x,q g y) ∈ s

variable {p q : G →* Equiv.Perm I} {s : Finset (I × I)} {x y : I}

/-- Equal stabilizers make the proposed pairing well-defined in both directions. -/
private theorem transport (h : ∀ g, p g x = x ↔ q g y = y) (g k : G) :
    p g x = p k x ↔ q g y = q k y := by
  have e := h (k⁻¹ * g)
  rw [map_mul,map_mul,map_inv,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at e
  change (p k).symm (p g x) = x ↔ (q k).symm (q g y) = y at e
  rwa [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at e

variable [Fintype I]

private theorem spare (m : Pairing p q s)
    (counts : ∀ P : G → Prop, Nat.card {i : I // ∀ g, p g i = i ↔ P g} =
      Nat.card {j : I // ∀ g, q g j = j ↔ P g})
    (hx : ∀ j, (x,j) ∉ s) :
    ∃ y, (∀ g, p g x = x ↔ q g y = y) ∧ ∀ i, (i,y) ∉ s := by
  classical
  let P := fun g => p g x = x
  let A := {i : I // ∀ g, p g i = i ↔ P g}
  let B := {j : I // ∀ g, q g j = j ↔ P g}
  by_contra h
  have cover (b : B) : ∃ i, (i,b.val) ∈ s := by
    by_contra miss
    exact h ⟨b.val,fun g => (b.property g).symm,fun i e => miss ⟨i,e⟩⟩
  let f := fun b => (cover b).choose
  have hf (b : B) : (f b,b.val) ∈ s := (cover b).choose_spec
  let back : B → A := fun b => ⟨f b,fun g =>
    (m.unique (m.stable (hf b) g) (hf b)).trans (b.property g)⟩
  have inj : Function.Injective back := by
    intro a b e
    exact Subtype.ext ((m.unique (hf a) (hf b)).mp (congrArg Subtype.val e))
  have sur := ((Nat.bijective_iff_injective_and_card back).mpr ⟨inj,(counts P).symm⟩).2
  obtain ⟨b,e⟩ := sur ⟨x,fun _ => Iff.rfl⟩
  have eq : f b = x := congrArg Subtype.val e
  exact hx b.val (eq ▸ hf b)

private theorem extend (m : Pairing p q s) (hx : ∀ j, (x,j) ∉ s)
    (hy : ∀ i, (i,y) ∉ s) (h : ∀ g, p g x = x ↔ q g y = y) :
    ∃ t, Pairing p q t ∧ s ⊂ t := by
  classical
  let t := Finset.univ.filter fun z : I × I => z ∈ s ∨ ∃ g, p g x = z.1 ∧ q g y = z.2
  have mem (u v : I) : (u,v) ∈ t ↔ (u,v) ∈ s ∨ ∃ g, p g x = u ∧ q g y = v := by
    simp [t]
  have apart {u v : I} (old : (u,v) ∈ s) (g : G) : u = p g x ↔ v = q g y := by
    have e := m.stable old g⁻¹
    rw [map_inv,map_inv] at e
    change ((p g).symm u,(q g).symm v) ∈ s at e
    constructor
    · intro eq
      rw [eq,Equiv.symm_apply_apply] at e
      exact (hx _ e).elim
    intro eq
    rw [eq,Equiv.symm_apply_apply] at e
    exact (hy _ e).elim
  refine ⟨t,⟨?_,?_⟩,?_,?_⟩
  · intro a b c d ab cd
    rcases (mem _ _).mp ab with old | ⟨g,rfl,rfl⟩ <;>
      rcases (mem _ _).mp cd with old' | ⟨k,rfl,rfl⟩
    · exact m.unique old old'
    · exact apart old k
    · exact (eq_comm.trans (apart old' g)).trans eq_comm
    exact transport h g k
  · intro a b ab g
    apply (mem _ _).mpr
    rcases (mem _ _).mp ab with old | ⟨k,rfl,rfl⟩
    · exact .inl (m.stable old g)
    exact .inr ⟨g*k,by rw [map_mul,Equiv.Perm.mul_apply],by rw [map_mul,Equiv.Perm.mul_apply]⟩
  · rintro ⟨a,b⟩ ab
    exact (mem a b).mpr (.inl ab)
  intro sub
  exact hx y (sub ((mem x y).mpr (.inr ⟨1,by simp,by simp⟩)))

theorem conjugate (p q : G →* Equiv.Perm I)
    (counts : ∀ P : G → Prop, Nat.card {i : I // ∀ g, p g i = i ↔ P g} =
      Nat.card {j : I // ∀ g, q g j = j ↔ P g}) :
    ∃ u : Equiv.Perm I, ∀ g i, u (p g i) = q g (u i) := by
  classical
  let S := (Finset.univ : Finset (I × I)).powerset.filter (Pairing p q)
  have mem (s) : s ∈ S ↔ Pairing p q s := by simp [S]
  have init : S.Nonempty := ⟨∅,(mem _).mpr ⟨by simp,by simp⟩⟩
  obtain ⟨s,hs,maximal⟩ := S.exists_max_image Finset.card init
  have m := (mem s).mp hs
  have full (x : I) : ∃ y, (x,y) ∈ s := by
    by_contra h
    have hx : ∀ j, (x,j) ∉ s := fun j z => h ⟨j,z⟩
    obtain ⟨y,e,hy⟩ := spare m counts hx
    obtain ⟨t,mt,lt⟩ := extend m hx hy e
    exact (Finset.card_lt_card lt).not_ge (maximal t ((mem t).mpr mt))
  let f := fun x => (full x).choose
  have hf (x : I) : (x,f x) ∈ s := (full x).choose_spec
  have inj : Function.Injective f := fun a b e => (m.unique (hf a) (hf b)).mpr e
  refine ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩, fun g i => ?_⟩
  exact (m.unique (hf (p g i)) (m.stable (hf i) g)).mp rfl

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
