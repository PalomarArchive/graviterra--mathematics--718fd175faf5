module

public import TetraStereo.Combinatorics.UniversalMolClarCube
public import Mathlib.Algebra.Order.Group.Nat

@[expose] public section

/-! # Weighted upper certificates and simultaneous sextet witnesses

A certificate explores short non-backtracking walks. Every unclosed
prefix must either have accumulated its price or admit the next step.
This yields a bound for *all* matchings without listing them.
-/
namespace TetraStereo.Clar
open Finset Equiv
open scoped Classical
variable {I : Type*} [DecidableEq I]

structure Patch (I : Type*) where
  right : I → List I
  left : I → List I
  price : I → ℕ

def Patch.edge (g : Patch I) (i j : I) := j ∈ g.right i

def Patch.check (g : Patch I) : ℕ → ℕ → List I → Option I → I → Bool
  | 0, _, _, _, _ => false
  | fuel+1, cost, seen, prev, i =>
      if cost ≤ g.price i then true else
      (g.right i).all fun j => if some j = prev then true else
        (g.left j).all fun k => if k = i then true else
          !(decide (k ∈ seen)) &&
            g.check fuel (cost - g.price i) (i :: seen) (some j) k

variable {g : Patch I} {P Q : Perm I}
def Patch.mirrored (g : Patch I) := ∀ i, ∀ j ∈ g.right i, i ∈ g.left j

theorem cost_bound (mirror : g.mirrored) (hp : Allowed g.edge P) (hq : Allowed g.edge Q)
    {S : Finset (Sites I)} (ip : internal P S) (iq : internal Q S)
    (fuel cost : ℕ) (seen : List I) (prev : Option I) (i : I)
    (hi : Sum.inr i ∈ S) (ne : Q i ≠ P i) (fresh : i ∉ seen)
    (incoming : prev = none ∨ prev = some (P i))
    (ok : g.check fuel cost seen prev i = true)
    (A : Finset I) (sub : ∀ j, Sum.inr j ∈ S → j ∉ seen → j ∈ A) :
    cost ≤ ∑ j ∈ A, g.price j := by
  induction fuel generalizing cost seen prev i A with
  | zero => simp [Patch.check] at ok
  | succ fuel ih =>
    rw [← add_sum_erase _ _ (sub i hi fresh)]
    by_cases done : cost ≤ g.price i
    · exact done.trans (Nat.le_add_right _ _)
    have neq : some (Q i) ≠ prev := by rcases incoming with e|e <;> simp [e,ne]
    rw [Patch.check,ite_eq_right done] at ok
    have h := List.all_eq_true.mp ok (Q i) (hq i)
    simp only [ite_eq_right neq] at h
    let k := P.symm (Q i)
    have ek : P k = Q i := P.apply_symm_apply _
    have nk : k ≠ i := fun he => ne (ek.symm.trans (congrArg P he))
    have hk : k ∈ g.left (Q i) := by rw [← ek]; exact mirror k _ (hp k)
    have c := List.all_eq_true.mp h k hk
    simp only [ite_eq_right nk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at c
    have right : Sum.inr k ∈ S := (ip k).mp (by rw [ek]; exact (iq i).mpr hi)
    have changed : Q k ≠ P k := fun e => nk (Q.injective (e.trans ek))
    have rem := ih (cost - g.price i) (i::seen) (some (Q i)) k right changed
      (by simp [nk,c.1]) (.inr (by rw [ek])) c.2 (A.erase i) (by
        intro j hj hne
        simp only [List.mem_cons, not_or] at hne
        exact mem_erase.mpr ⟨hne.1,sub j hj hne.2⟩)
    omega

variable [Fintype I] {n : ℕ}

theorem Pack.budget (h : Pack g.edge n) (mirror : g.mirrored) (fuel cost : ℕ)
    (ok : ∀ i, g.check fuel cost [] none i = true) :
    n * cost ≤ ∑ j, g.price j := by
  obtain ⟨P,S,hp,sep,alt⟩ := h
  let A (i : Fin n) := univ.filter fun j => Sum.inr j ∈ S i
  have pay (i : Fin n) : cost ≤ ∑ j ∈ A i, g.price j := by
    obtain ⟨ip,Q,hq,iq,j,hj,ne⟩ := alt i
    exact cost_bound mirror hp hq ip iq fuel cost [] none j hj ne (by simp) (.inl rfl)
      (ok j) (A i) (fun k hk _ => mem_filter.mpr ⟨mem_univ _,hk⟩)
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) A := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro k hi hj
    exact disjoint_left.mp (sep i j ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  calc
    _ = ∑ _i : Fin n, cost := by simp
    _ ≤ ∑ i, ∑ j ∈ A i, g.price j := sum_le_sum fun i _ => pay i
    _ = ∑ j ∈ univ.biUnion A, g.price j := (sum_biUnion dis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

/-- A Clar witness has three right sites per region and the new matching
moves all three. In a bipartite graph this is a single alternating 6-cycle. -/
def Sextets (E : I → I → Prop) (n : ℕ) : Prop :=
  ∃ (P Q : Perm I) (tag : I → Option (Fin n)), Allowed E P ∧ Allowed E Q ∧
    (∀ j, tag (P.symm (Q j)) = tag j) ∧
    (∀ j, tag j ≠ none → Q j ≠ P j) ∧
    ∀ k, (univ.filter (fun j => tag j = some k)).card = 3

omit [DecidableEq I] in
theorem Sextets.pack {E : I → I → Prop} (h : Sextets E n) : Pack E n := by
  obtain ⟨P,Q,tag,hp,hq,preserve,move,size⟩ := h
  let S (k : Fin n) : Finset (Sites I) :=
    univ.filter fun j => Sum.elim (tag ∘ P.symm) tag j = some k
  refine ⟨P,S,hp,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro a ha hb
    exact ne (Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  · intro i
    have pos : 0 < (univ.filter fun j => tag j = some i).card := by rw [size]; decide
    obtain ⟨j,hj⟩ := card_pos.mp pos
    have tj := (mem_filter.mp hj).2
    exact ⟨by intro k; simp [S], Q, hq, by intro k; simp [S,preserve],
      j,by simp [S,tj],move _ (by simp [tj])⟩

/-- The capacity statement separates the graph certificate from the inverse
problem. No premise about measurement outcomes enters the packing bound. -/
def Capacity (E : I → I → Prop) (n : ℕ) : Prop :=
  (∀ (f : Poly (Sites I)) (x : Bits I), Expansion E f → Thin f → Based (pt x) f →
    ∃ s : Finset (Poly (Sites I)), s.card ≤ 2^n ∧
      ∀ p, p ∈ s ↔ Based (pt x) p ∧ Thin p ∧ Same p f) ∧
  ∃ (x : Bits I) (s : Finset (Poly (Sites I))), s.card = 2^n ∧
    (∀ p ∈ s, Based (pt x) p ∧ Thin p ∧ Nonempty (Expansion E p)) ∧
    ∀ p ∈ s, ∀ q ∈ s, Same p q

omit [DecidableEq I] in
theorem capacity [Nonempty I] {E : I → I → Prop} (c : Chart E) (lo : Pack E n)
    (hi : ∀ m, Pack E m → m ≤ n) : Capacity E n := by
  refine ⟨?_,honeycomb_lower c lo⟩
  intro f x a t b
  obtain ⟨m,h,s,size,spec⟩ := honeycomb_upper c a t b
  exact ⟨s,size.trans_le (Nat.pow_le_pow_right (by decide) (hi m h)),spec⟩

assert_kernel_only cost_bound
assert_kernel_only Pack.budget
assert_kernel_only Sextets.pack
assert_kernel_only capacity
end TetraStereo.Clar
