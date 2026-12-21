module

public import TetraStereo.Combinatorics.UniversalMolClarTorusMarkers

@[expose] public section

/-! # Every sextet pays for a different marked site

A fixed-point-free permutation of three sites is a three-cycle.
The two drawings therefore supply an actual six-cycle for each tag.
The marked-site transversal bounds their total number.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {n : ℕ}

theorem alternating_triple (P Q : Perm I) (tag : I → Option (Fin n))
    (invariant : ∀ x, tag (P.symm (Q x)) = tag x)
    (moved : ∀ x, tag x ≠ none → Q x ≠ P x)
    (t : Fin n) (size : (univ.filter fun x => tag x = some t).card = 3) :
    ∃ i j k, tag i = some t ∧ tag j = some t ∧ tag k = some t ∧
      i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ Q i = P j ∧ Q j = P k ∧ Q k = P i := by
  obtain ⟨i,j,k,ij,ik,jk,e⟩ := card_eq_three.mp size
  have tag_iff (x) : tag x = some t ↔ x = i ∨ x = j ∨ x = k := by
    simpa using (show x ∈ univ.filter (fun x => tag x = some t) ↔ x ∈ ({i,j,k} : Finset I)
      by rw [e])
  have hi := (tag_iff i).mpr (.inl rfl)
  have hj := (tag_iff j).mpr (.inr (.inl rfl))
  have hk := (tag_iff k).mpr (.inr (.inr rfl))
  have choices (x) (hx : tag x = some t) : Q x = P i ∨ Q x = P j ∨ Q x = P k := by
    simpa only [Equiv.symm_apply_eq] using
      (tag_iff _).mp ((invariant x).trans hx)
  have out (x) (hx : tag x = some t) : Q x ≠ P x := moved x (by simp [hx])
  rcases (choices i hi).resolve_left (out i hi) with a|a
  · have c : Q k = P i := (choices k hk).resolve_right
      (not_or.mpr ⟨fun f => ik (Q.injective (a.trans f.symm)),out k hk⟩)
    have b : Q j = P k := ((choices j hj).resolve_left
      (fun f => jk (Q.injective (f.trans c.symm)))).resolve_left (out j hj)
    exact ⟨i,j,k,hi,hj,hk,ij,jk,ik.symm,a,b,c⟩
  · have c : Q j = P i := (choices j hj).resolve_right
      (not_or.mpr ⟨out j hj,fun f => ij (Q.injective (a.trans f.symm))⟩)
    have b : Q k = P j := ((choices k hk).resolve_left
      (fun f => jk (Q.injective (c.trans f.symm)))).resolve_right (out k hk)
    exact ⟨i,k,j,hi,hk,hj,ik,jk.symm,ij.symm,a,b,c⟩

variable {h : ℕ}

def markLabel (P : Perm (Idx h)) (tag : Idx h → Option (Fin n)) (p : Fin h × ↥marks) :=
  Sum.elim (fun l => tag (P.symm (p.1,l))) (fun r => tag (p.1,r)) p.2.val

theorem found_mark (P Q : Perm (Idx h)) (tag : Idx h → Option (Fin n))
    (hp : Allowed (edge h) P) (hq : Allowed (edge h) Q)
    (invariant : ∀ x, tag (P.symm (Q x)) = tag x)
    (moved : ∀ x, tag x ≠ none → Q x ≠ P x)
    (t : Fin n) (size : (univ.filter fun x => tag x = some t).card = 3) :
    ∃ p, markLabel P tag p = some t := by
  obtain ⟨i,j,k,hi,hj,hk,ij,jk,ki,a,b,c⟩ :=
    alternating_triple P Q tag invariant moved t size
  have u : edge h i (P j) := a ▸ hq i
  have v : edge h j (P k) := b ▸ hq j
  have w : edge h k (P i) := c ▸ hq k
  have right (x : Idx h) (hx : tag x = some t) (m : Sum.inr x.2 ∈ marks) :
      ∃ p, markLabel P tag p = some t := ⟨(x.1,⟨_,m⟩),hx⟩
  have left (x : Idx h) (hx : tag x = some t) (m : Sum.inl (P x).2 ∈ marks) :
      ∃ p, markLabel P tag p = some t := by
    refine ⟨((P x).1,⟨_,m⟩),?_⟩
    change tag (P.symm (P x)) = some t
    rwa [symm_apply_apply]
  rcases marked u (hp j) v (hp k) w (hp i) ij jk ki
      (P.injective.ne jk) (P.injective.ne ki) (P.injective.ne ij) with m|m|m|m|m|m
  · exact right _ hi m
  · exact left _ hj m
  · exact right _ hj m
  · exact left _ hk m
  · exact right _ hk m
  · exact left _ hi m

theorem upper (s : Sextets (edge h) n) : n ≤ 7*h := by
  obtain ⟨P,Q,tag,hp,hq,f,g,m⟩ := s
  choose x hx using fun t => found_mark P Q tag hp hq f g t (m t)
  have inj : Function.Injective x := by
    intro i j e
    exact Option.some.inj ((hx i).symm.trans ((congrArg (markLabel P tag) e).trans (hx j)))
  simpa [mark_count,Nat.mul_comm] using Fintype.card_le_of_injective x inj

assert_kernel_only alternating_triple
assert_kernel_only found_mark
assert_kernel_only upper
end
end TetraStereo.Clar.Torus
