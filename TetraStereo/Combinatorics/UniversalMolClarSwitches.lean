module

public import TetraStereo.Combinatorics.UniversalMolClarFaces
public import TetraStereo.Combinatorics.UniversalMolClarRim
public import TetraStereo.Combinatorics.UniversalMolClarArea

@[expose] public section

/-! # Turning arbitrary alternating regions into disjoint height changes -/
namespace TetraStereo.Clar.Hex
open Finset _root_.TetraStereo.Clar.Dual Equiv
open scoped Classical
noncomputable section
variable {I K : Type*} {E : I → I → Prop} {a : Chart E} {B : Finset Point}
    {P : Perm I} {Q : K → Perm I} {n : ℕ}

structure Switches (E : I → I → Prop) (P : Perm I) (Q : K → Perm I) : Prop where
  base : Allowed E P
  alt : ∀ i, Allowed E (Q i)
  active : ∀ i, ∃ r, Q i r ≠ P r
  sep : ∀ i j, i ≠ j → ∀ r, Q i r ≠ P r → Q j r = P r

variable [Fintype I]

theorem switches (p : Pack E n) :
    ∃ (P : Perm I) (Q : Fin n → Perm I), Switches E P Q := by
  obtain ⟨P,S,hp,sep,h⟩ := p
  have one (i : Fin n) : ∃ T : Perm I, Allowed E T ∧ (∃ r, T r ≠ P r) ∧
      ∀ r, T r ≠ P r → Sum.inr r ∈ S i := by
    obtain ⟨ip,Q,hq,iq,j,hj,nj⟩ := h i
    let t (r : I) := if Sum.inr r ∈ S i then Q r else P r
    have mem (r : I) : Sum.inl (t r) ∈ S i ↔ Sum.inr r ∈ S i := by
      unfold t
      split
      · exact iq r
      · exact ip r
    have inj : Function.Injective t := by
      intro u v e
      have eq : Sum.inr u ∈ S i ↔ Sum.inr v ∈ S i := by rw [← mem u,e,mem v]
      simp only [t,eq] at e
      split at e
      · exact Q.injective e
      · exact P.injective e
    refine ⟨ofBijective t (Finite.injective_iff_bijective.mp inj),?_,⟨j,?_⟩,?_⟩
    · intro r
      change E r (t r)
      unfold t; split
      · exact hq r
      · exact hp r
    · change t j ≠ P j
      simpa [t,hj] using nj
    · intro r ne
      exact by_contra fun no => ne (ite_eq_right no)
  choose Q ok active inside using one
  refine ⟨P,Q,hp,ok,active,?_⟩
  intro i j ne r hi
  exact by_contra fun hj => disjoint_left.mp (sep _ _ ne) (inside i r hi) (inside j r hj)

omit [Fintype I] in
theorem changed {p q : Perm I} (e : Edge E) (h : price p e ≠ price q e) :
    q (R e) ≠ p (R e) := by
  intro eq
  simp [price,eq] at h

theorem potentials (G : Solid a B) (W : Switches E P Q) :
    ∃ x : K → Face B → ℤ, Changes (net a B) (price P) x ∧
      ∀ i e, drop (net a B) (x i) e = price P e - price (Q i) e := by
  have h (i : K) : Regular (fun e : Edge E => price P e - price (Q i) e) 0 :=
    (priced W.base).sub (priced (W.alt i))
  choose x base diff using fun i => integrate G (h i)
  let D := net a B
  refine ⟨x,⟨base,?_,?_,?_⟩,diff⟩
  · intro i
    obtain ⟨r,ne⟩ := W.active i
    by_contra! zero
    have m := diff i (chosen W.base r)
    simp [drop,zero,price,ne] at m
  · intro i j ne e step
    have n : price P e ≠ price (Q i) e := sub_ne_zero.mp
      ((diff i e).symm.trans_ne (sub_ne_zero.mpr step))
    have eq := W.sep i j ne (R e) (changed e n)
    apply sub_eq_zero.mp
    exact (diff j e).trans (by simp [price,eq])
  · intro i e lt
    have pos : 0 < price P e - price (Q i) e :=
      (diff i e) ▸ (show 0 < drop D (x i) e from sub_pos.mpr lt)
    have eq := forces (show 0 < price P e by have := nonneg (Q i) e; omega)
    exact ite_eq_left eq

variable {x : K → Face B → ℤ} {S : Finset (Face B)} {i j : K}

theorem three_changes (G : Solid a B) (W : Switches E P Q)
    (diff : ∀ i e, drop (net a B) (x i) e = price P e - price (Q i) e)
    (inner : none ∉ S) (st : Stable (net a B) (x i) S)
    (ne : j ≠ i) (touch : Touch (net a B) (x j) S) :
    3 ≤ (univ.filter fun r => Q j r ≠ P r ∧ Local a S r).card := by
  let D := net a B
  let Good (r : I) := Q j r ≠ P r ∧ Local a S r
  have closed (e : Edge E) (move : Q j (R e) ≠ P (R e)) : D.s e ∈ S ↔ D.t e ∈ S := by
    have eq := W.sep j i ne _ move
    apply st
    exact sub_eq_zero.mp ((diff i e).trans (by simp [price,eq]))
  have point (e : Edge E) (move : Q j (R e) ≠ P (R e))
      (m : D.s e ∈ S ∨ D.t e ∈ S) : Good (R e) := by
    have h := closed e move
    have s : D.s e ∈ S := m.elim id h.mpr
    exact ⟨move, full_row G inner e ⟨s,h.mp s⟩
      fun d eq => closed d (by rw [eq]; exact move)⟩
  obtain ⟨e,he,nonconst⟩ := touch
  have start := point e (changed e (sub_ne_zero.mp
    ((diff j e).symm.trans_ne (sub_ne_zero.mpr nonconst)))) he
  let r := R e
  let next (u : I) := P.symm (Q j u)
  have bond (u : I) : P (next u) = Q j u := P.apply_symm_apply _
  have away (u : I) (hu : Good u) : next u ≠ u :=
    fun eq => hu.1 ((bond u).symm.trans (congrArg P eq))
  have follow (u : I) (hu : Good u) : Good (next u) := by
    have m : Q j (next u) ≠ P (next u) :=
      fun eq => away u hu ((Q j).injective (eq.trans (bond u)))
    have z : PairIn D S (chosen (W.alt j) u) := pair_local _ hu.2
    exact point (chosen W.base (next u)) m
      (touch_star (chosen (W.alt j) u) (chosen W.base (next u)) (.inr (bond u).symm) z)
  have h₁ := follow r start
  have h₂ := follow _ h₁
  have nr := away r start
  have nn := away _ h₁
  have no : next (next r) ≠ r := by
    intro eq
    have b : Q j (next r) = P r := (bond _).symm.trans (congrArg P eq)
    have n := a.near (next r) _ (W.alt j (next r))
    have p := a.near (next r) _ (W.base (next r))
    rw [b] at n
    rw [bond] at p
    exact nr (a.ri (no_square n p (a.near r _ (W.base r)) (a.near r _ (W.alt j r))
      (a.li.ne start.1.symm)))
  let T : Finset I := {r,next r,next (next r)}
  have size : T.card = 3 := by simp [T,nr.symm,no.symm,nn.symm]
  refine size.symm.trans_le (card_le_card ?_)
  intro u hu
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [T,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact start
  · exact h₁
  · exact h₂

theorem area (G : Solid a B) (W : Switches E P Q)
    (diff : ∀ i e, drop (net a B) (x i) e = price P e - price (Q i) e) :
    Area (net a B) x := by
  intro i S inner st J pos notmem meet
  let T (j : K) := univ.filter fun r => Q j r ≠ P r ∧ Local a S r
  have sep : Set.PairwiseDisjoint (↑J) T := by
    intro j _ k _ ne
    apply disjoint_left.mpr
    intro r hj hk
    exact (mem_filter.mp hk).2.1 (W.sep j k ne r (mem_filter.mp hj).2.1)
  have low : 3 * J.card ≤ (J.biUnion T).card := by
    rw [card_biUnion sep]
    calc
      _ = ∑ _j ∈ J, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun j hj => three_changes G W diff inner st
        (fun eq => notmem (eq ▸ hj)) (meet j hj)
  have jp := card_pos.mpr pos
  have upper := room (a := a) inner (J.biUnion T) (by omega) (by
    intro r hr
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp hm).2.2)
  omega

assert_kernel_only potentials
assert_kernel_only three_changes
assert_kernel_only area
end
end TetraStereo.Clar.Hex
