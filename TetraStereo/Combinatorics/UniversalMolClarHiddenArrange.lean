module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenLayout
public import TetraStereo.Combinatorics.UniversalMolClarBudget

@[expose] public section

/-! # Extracting a layout from any simultaneous sextet packing -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

universe u
variable {I : Type u} [Fintype I] {E : I → I → Prop} {n : ℕ}

theorem arrange (s : Sextets E n) :
    ∃ J : Type u, Nonempty (Fintype J) ∧ ∃ l : Layout I J n, l.Valid E := by
  obtain ⟨P,Q,t,hp,hq,stay,move,size⟩ := s
  let H := Q.trans P.symm
  let S (k : Fin n) := univ.filter (fun j => t j = some k)
  have tag (k : Fin n) (i : I) : i ∈ S k ↔ t i = some k := by simp [S]
  have cyclic (k : Fin n) :
      ∃ p : Tri → I, Function.Injective p ∧ (∀ i, p i ∈ S k) ∧
        (∀ i, p (turn i) = H (p i)) ∧ (∀ v ∈ S k, ∃ i, p i = v) := by
    refine label_cycle H (size k) ?_ ?_
    · intro v hv
      exact (tag _ _).mpr ((stay v).trans ((tag _ _).mp hv))
    intro v hv e
    apply move v (by simp [(tag _ _).mp hv])
    change P.symm (Q v) = v at e
    exact (P.symm_apply_eq).mp e
  choose p inj inside cyc cover using cyclic
  let J := {j // t j = none}
  let R : (Fin n × Tri) ⊕ J → I := Sum.elim (fun b => p b.1 b.2) Subtype.val
  have row (k i) : t (p k i) = some k := (tag _ _).mp (inside k i)
  have bij : Function.Bijective R := by
    constructor
    · rintro (⟨a,i⟩|x) (⟨b,j⟩|y) u
      · change p a i = p b j at u
        have ab := congrArg t u
        rw [row,row] at ab
        cases Option.some.inj ab
        rw [inj a u]
      · have e : t (p a i) = t y.val := congrArg t u
        rw [row,y.property] at e
        contradiction
      · have e : t x.val = t (p b j) := congrArg t u
        rw [row,x.property] at e
        contradiction
      exact congrArg Sum.inr (Subtype.ext u)
    intro v
    cases e : t v with
    | none => exact ⟨.inr ⟨v,e⟩,rfl⟩
    | some k =>
      obtain ⟨i,eq⟩ := cover k v ((tag k v).mpr e)
      exact ⟨.inl (k,i),eq⟩
  let e := Equiv.ofBijective R bij
  let l : Layout I J n := ⟨e,e.trans P⟩
  refine ⟨J,⟨inferInstance⟩,l,?_⟩
  intro a v
  obtain ⟨⟨k,i⟩|j,rfl⟩ := l.R.surjective v
  · rw [Layout.face]
    change E (p k i) (P (p k (step (a k) i)))
    cases d : a k
    · exact hp _
    change E (p k i) (P (p k (turn i)))
    rw [cyc]
    simpa [H] using hq (p k i)
  rw [Layout.tail]
  exact hp _

assert_kernel_only arrange

end
end TetraStereo.Clar.Hidden
