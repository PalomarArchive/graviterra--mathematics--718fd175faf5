module

public import TetraStereo.Combinatorics.UniversalMolClarEarForward

@[expose] public section

/-! # Restriction to a subgraph with a matchable complement

The left and right embeddings are independent. The auxiliary
permutation only supplies bonds outside the embedding. On the
embedded sites it identifies the two copies of the old index set.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching
open scoped Classical
noncomputable section
variable {I J : Type*} {E : I → I → Prop} {F : J → J → Prop}

structure Extension (E : I → I → Prop) (F : J → J → Prop) where
  R : I ↪ J
  T : Perm J
  bonds : ∀ i j, E i j → F (R i) (T (R j))
  fixed : ∀ k, k ∉ Set.range R → F k (T k)

namespace Extension
variable (a : Extension E F) {P : Perm I}

def liftMap (P : Perm I) (k : J) :=
  if h : k ∈ Set.range a.R then a.T (a.R (P h.choose)) else a.T k

theorem inside (P : Perm I) (i : I) : a.liftMap P (a.R i) = a.T (a.R (P i)) := by
  have h : a.R i ∈ Set.range a.R := ⟨i,rfl⟩
  rw [liftMap,dite_eq_left h,a.R.injective h.choose_spec]

theorem outside (P : Perm I) {k : J} (h : k ∉ Set.range a.R) :
    a.liftMap P k = a.T k := dite_eq_right h

theorem injective (P : Perm I) : Function.Injective (a.liftMap P) := by
  intro i j eq
  by_cases hi : i ∈ Set.range a.R
  · obtain ⟨i,rfl⟩ := hi
    rw [inside] at eq
    by_cases hj : j ∈ Set.range a.R
    · obtain ⟨j,rfl⟩ := hj
      rw [inside] at eq
      exact congrArg a.R (P.injective (a.R.injective (a.T.injective eq)))
    rw [outside a P hj] at eq
    exact (hj ⟨_,a.T.injective eq⟩).elim
  rw [outside a P hi] at eq
  by_cases hj : j ∈ Set.range a.R
  · obtain ⟨j,rfl⟩ := hj
    rw [inside] at eq
    exact (hi ⟨_,a.T.injective eq.symm⟩).elim
  rw [outside a P hj] at eq
  exact a.T.injective eq

variable [Fintype J]

def lift (P : Perm I) : Perm J :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (a.injective P))

theorem ok (h : Allowed E P) : Allowed F (a.lift P) := by
  intro j
  change F j (a.liftMap P j)
  by_cases hj : j ∈ Set.range a.R
  · obtain ⟨i,rfl⟩ := hj
    rw [inside]
    exact a.bonds _ _ (h _)
  rw [outside a P hj]
  exact a.fixed _ hj

def embed (d : Double E) : Double F :=
  let p := a.lift (pair d).1
  let q := a.lift (pair d).2
  ⟨code p q,⟨(p,q),a.ok d.property.choose_spec.1,a.ok d.property.choose_spec.2.1,rfl⟩⟩

theorem embed_inj : Function.Injective a.embed := by
  intro d e h
  apply Subtype.ext
  rw [← d.property.choose_spec.2.2,← e.property.choose_spec.2.2]
  funext i
  have k := congrFun (congrArg Subtype.val h) (a.R i)
  change s(a.liftMap (pair d).1 (a.R i),a.liftMap (pair d).2 (a.R i)) =
    s(a.liftMap (pair e).1 (a.R i),a.liftMap (pair e).2 (a.R i)) at k
  simp only [inside,Sym2.eq_iff,Equiv.apply_eq_iff_eq,a.R.injective.eq_iff] at k
  exact Sym2.eq_iff.mpr k

def restrict (z : Bits J) : Bits I :=
  Sum.elim (fun i => z (.inl (a.T (a.R i)))) (fun i => z (.inr (a.R i)))
def admitted (z : Bits J) :=
  ∀ k, k ∉ Set.range a.R → z (.inl (a.T k)) = z (.inr k)

theorem test (P : Perm I) (z : Bits J) :
    fits (a.lift P) z ↔ fits P (a.restrict z) ∧ a.admitted z := by
  change (∀ k, z (.inl (a.liftMap P k)) = z (.inr k)) ↔ _
  constructor
  · intro f
    exact ⟨fun i => by simpa only [inside] using! f (a.R i),
      fun k hk => by simpa only [outside a P hk] using f k⟩
  · rintro ⟨m,h⟩ k
    by_cases t : k ∈ Set.range a.R
    · obtain ⟨i,rfl⟩ := t;rw [inside];exact m i
    rw [outside a P t];exact h _ t

theorem read (d : Double E) (z : Bits J) :
    entry (a.embed d) z = if a.admitted z then entry d (a.restrict z) else 0 := by
  have h : compatible (a.embed d) z ↔ a.admitted z ∧ compatible d (a.restrict z) := by
    rw [pair_test (P := a.lift (pair d).1) (Q := a.lift (pair d).2) (a.embed d) rfl,
      test,test,compatible]
    tauto
  rw [entry,entry,h]
  split_ifs <;> simp_all

variable [Fintype I]
include a in
theorem inherited (h : Independent F) : Independent E := by
  intro b rel
  apply reindex h a.embed b _ (fun _ _ _ _ e => a.embed_inj e)
  intro z
  by_cases w : a.admitted z
  · simpa only [read,ite_eq_left w] using rel (a.restrict z)
  simp [read,w]

assert_kernel_only inherited
end Extension

variable {u v : I} [Fintype I]

theorem fusion (uv : E u v) : Independent (extend E u v) ↔ Independent E := by
  let a : Extension E (extend E u v) :=
    { R := ⟨Sum.inl,Sum.inl_injective⟩
      T := Equiv.refl _
      bonds := fun _ _ h => h
      fixed := by
        rintro (i|b) h
        · exact (h ⟨i,rfl⟩).elim
        cases b <;> simp [extend] }
  exact ⟨a.inherited,forward uv⟩

assert_kernel_only fusion
end
end TetraStereo.Clar.Ear
