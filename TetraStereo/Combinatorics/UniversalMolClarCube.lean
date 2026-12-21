module

public import TetraStereo.Combinatorics.UniversalMolClarPacking
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Simultaneous independent switches and a sharp lower bound -/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool
variable {I : Type*} {n : ℕ} {E : I → I → Prop}

def exchange (s b d : Word n) : Word n := fun i => if s i then d i else b i

def permute (s : Word n) : Word n × Word n ≃ Word n × Word n where
  toFun w := (exchange s w.1 w.2, exchange s w.2 w.1)
  invFun w := (exchange s w.1 w.2, exchange s w.2 w.1)
  left_inv w := by
    apply Prod.ext <;> funext i <;> cases h : s i <;> simp [exchange,h]
  right_inv w := by
    apply Prod.ext <;> funext i <;> cases h : s i <;> simp [exchange,h]

structure Cube (E : I → I → Prop) (n : ℕ) where
  T : Word n → Perm I
  ok : ∀ b, Allowed E (T b)
  inj : Function.Injective T
  swap : ∀ (s b d : Word n) i,
    (T (exchange s b d) i = T b i ∧ T (exchange s d b) i = T d i) ∨
    (T (exchange s b d) i = T d i ∧ T (exchange s d b) i = T b i)

variable [Fintype I]

theorem Pack.cube (h : Pack E n) : Nonempty (Cube E n) := by
  obtain ⟨P,S,hp,sep,h⟩ := h
  choose Q ok keep dif using fun i => (h i).2
  let inside (j : I) (k : Fin n) := Sum.inr j ∈ S k
  let F (b : Word n) (j : I) := if e : ∃ k, inside j k then
    if b e.choose then Q e.choose j else P j else P j
  have onS (b : Word n) (j : I) (k : Fin n) (hj : inside j k) :
      F b j = if b k then Q k j else P j := by
    have e : ∃ k, inside j k := ⟨k,hj⟩
    have he : e.choose = k := by
      by_contra ne
      exact disjoint_left.mp (sep _ _ ne) e.choose_spec hj
    simp only [F,dite_eq_left e,he]
  have off (b : Word n) (j : I) (hj : ¬∃ k, inside j k) : F b j = P j := dite_eq_right hj
  have closed (b : Word n) (j : I) (k : Fin n) :
      Sum.inl (F b j) ∈ S k ↔ inside j k := by
    by_cases e : ∃ t, inside j t
    · obtain ⟨t,ht⟩ := e
      rw [onS b j t ht]
      split
      · by_cases eq : t = k
        · subst t; exact keep k j
        · exact iff_of_false
            (fun he => disjoint_left.mp (sep _ _ eq) ((keep t j).mpr ht) he)
            (fun he => disjoint_left.mp (sep _ _ eq) ht he)
      · exact (h k).1 j
    · rw [off b j e]
      exact (h k).1 j
  have inj (b : Word n) : Function.Injective (F b) := by
    intro i j e
    have same (k) : inside i k ↔ inside j k := by rw [← closed b i, e, closed b j]
    by_cases a : ∃ k, inside i k
    · obtain ⟨k,hi⟩ := a
      rw [onS b i k hi, onS b j k ((same k).mp hi)] at e
      split at e
      · exact (Q k).injective e
      · exact P.injective e
    · rw [off b i a, off b j (by simpa only [same] using a)] at e
      exact P.injective e
  let T (b : Word n) := Equiv.ofBijective (F b) (Finite.injective_iff_bijective.mp (inj b))
  refine ⟨T, ?_, ?_, ?_⟩
  · intro b j
    change E j (F b j)
    by_cases e : ∃ k, inside j k
    · obtain ⟨k,hj⟩ := e
      rw [onS b j k hj]
      split
      · exact ok k j
      · exact hp j
    · rw [off _ _ e]
      exact hp j
  · intro b d eq
    funext k
    obtain ⟨j,hj,ne⟩ := dif k
    have e : F b j = F d j := DFunLike.congr_fun eq j
    rw [onS b j k hj, onS d j k hj] at e
    cases hb : b k <;> cases hd : d k <;> simp [hb,hd,ne,Ne.symm ne] at e ⊢
  · intro s b d j
    change (F _ _ = F _ _ ∧ F _ _ = F _ _) ∨ (F _ _ = F _ _ ∧ F _ _ = F _ _)
    by_cases e : ∃ k, inside j k
    · obtain ⟨k,hj⟩ := e
      cases he : s k <;> simp only [onS _ j k hj, exchange, he] <;> simp
    · simp only [off _ j e, and_self, or_self]

def bond (j i : I) : Poly (Sites I) :=
  C (2⁻¹ : ℂ) * (1 + X (.inl j) * X (.inr i))

def dimer (P : Perm I) : Poly (Sites I) := ∏ i, bond (P i) i

theorem thin_dimer (P : Perm I) : Thin (dimer P) := by
  intro i
  refine (degreeOf_prod_le _ _ _).trans ?_
  have b (j : I) : degreeOf i (bond (P j) j) ≤
      (if i = .inl (P j) then 1 else 0) + (if i = .inr j then 1 else 0) := by
    apply (degreeOf_C_mul_le _ _ _).trans
    apply (degreeOf_add_le _ _ _).trans
    rw [degreeOf_one]
    apply max_le (Nat.zero_le _)
    simpa only [degreeOf_X] using
      (degreeOf_mul_le i (X (.inl (P j)) : Poly (Sites I)) (X (.inr j)))
  refine (sum_le_sum (fun j _ => b j)).trans ?_
  rw [sum_add_distrib, Equiv.sum_comp P (fun k => if i = .inl k then (1 : ℕ) else 0)]
  cases i <;> simp

theorem eval_dimer (P : Perm I) (z : Bits I) :
    eval (pt z) (dimer P) = if fits P z then 1 else 0 := by
  have e (i : I) : eval (pt z) (bond (P i) i) =
      if z (.inl (P i)) = z (.inr i) then 1 else 0 := by
    cases h : z (.inl (P i)) <;> cases k : z (.inr i) <;>
      norm_num [bond, pt, h, k]
  simp only [dimer,map_prod,e,Fintype.prod_boole,fits]
  split_ifs with h <;> simp [h]

theorem bar_dimer (P : Perm I) : bar (dimer P) = dimer P := by
  simp [dimer,bond,bar,show conj (2 : ℂ) = 2 by simp [show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm]]


def phase (s b : Bool) : ℂ := if b then (if s then -Complex.I else Complex.I) else 1
def scalar (s b : Word n) := ∏ i, phase (s i) (b i)
def blank (n : ℕ) : Word n := fun _ => false

theorem scalar_ne (s b : Word n) : scalar s b ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases s i <;> cases b i <;> simp [phase]

theorem coefficients (s b d : Word n) :
    scalar s b * conj (scalar s d) =
    scalar (blank n) (exchange s b d) * conj (scalar (blank n) (exchange s d b)) := by
  simp only [scalar,map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases h : s i <;> cases hb : b i <;> cases hd : d i <;>
    simp [exchange,blank,h,hb,hd,phase]

namespace Cube
variable (a : Cube E n)

def wave (s : Word n) := ∑ b, C (scalar s b) * dimer (a.T b)

theorem thin (s : Word n) : Thin (a.wave s) := by
  intro i
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun b _ => (degreeOf_C_mul_le _ _ _).trans (thin_dimer (a.T b) i)

theorem expansion (s : Word n) : Nonempty (Expansion E (a.wave s)) := by
  let A := Function.extend a.T (scalar s) (fun _ => 0)
  have ea (b) : A (a.T b) = scalar s b := a.inj.extend_apply _ _ _
  refine ⟨univ.image a.T, A, ?_, ?_, ?_⟩
  · intro P hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    exact a.ok b
  · intro P hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    rw [ea]
    exact scalar_ne _ _
  · intro z
    rw [sum_image a.inj.injOn, wave, map_sum]
    apply sum_congr rfl
    intro b _
    rw [map_mul,eval_C,eval_dimer,ea]
    split <;> simp

theorem isolator [Nonempty I] (c : Chart E) (b : Word n) :
    ∃ z : Bits I, ∀ s, eval (pt z) (a.wave s) = scalar s b := by
  obtain ⟨v⟩ := ‹Nonempty I›
  obtain ⟨z,_,_,uniq,_⟩ := stripes c (a.ok b) v
  refine ⟨make (a.T b) z,fun s => ?_⟩
  rw [wave,map_sum,sum_eq_single_of_mem b (mem_univ _)]
  · rw [map_mul,eval_C,eval_dimer,ite_eq_left (show fits (a.T b) (make (a.T b) z)
      from fun _ => rfl),mul_one]
  · intro d _ ne
    have e : ¬ fits (a.T d) (make (a.T b) z) :=
      fun he => ne (a.inj (uniq _ (a.ok d) he))
    rw [map_mul,eval_dimer,ite_eq_right e,mul_zero]

theorem different [Nonempty I] (c : Chart E) : Function.Injective a.wave := by
  intro s t e
  funext k
  let u : Word n := fun j => decide (j = k)
  have single (v : Word n) : scalar v u = phase (v k) true := by
    unfold scalar
    rw [Fintype.prod_eq_single k (fun j ne => by simp [u,ne,phase])]
    simp [u]
  obtain ⟨z,hz⟩ := a.isolator c u
  have h := (hz s).symm.trans ((congrArg (eval (pt z)) e).trans (hz t))
  rw [single,single] at h
  have hi := congrArg Complex.im h
  cases hs : s k <;> cases ht : t k <;> first | rfl | norm_num [phase,hs,ht] at hi

theorem switched (s b d : Word n) : dimer (a.T b) * dimer (a.T d) =
    dimer (a.T (exchange s b d)) * dimer (a.T (exchange s d b)) := by
  simp only [dimer, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rcases a.swap s b d i with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2,mul_comm]

theorem same_norm (s : Word n) : normSq (a.wave s) = normSq (a.wave (blank n)) := by
  let term (v : Word n) (w : Word n × Word n) :=
    C (scalar v w.1 * conj (scalar v w.2)) * (dimer (a.T w.1) * dimer (a.T w.2))
  have formula (v) : normSq (a.wave v) = ∑ w, term v w := by
    rw [Fintype.sum_prod_type, normSq, wave, map_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro d _
    simp only [term,map_mul,bar_dimer]
    have ec (t : ℂ) : bar (C t : Poly (Sites I)) = C (conj t) := by simp [bar]
    rw [ec]
    ring
  rw [formula, formula]
  apply Fintype.sum_equiv (permute s)
  rintro ⟨b,d⟩
  simp only [term,permute,Equiv.coe_fn_mk,coefficients s b d,a.switched s b d]

end Cube

theorem honeycomb_lower [Nonempty I] (c : Chart E) (h : Pack E n) :
    ∃ (x : Bits I) (s : Finset (Poly (Sites I))), s.card = 2^n ∧
      (∀ p ∈ s, Based (pt x) p ∧ Thin p ∧ Nonempty (Expansion E p)) ∧
      ∀ p ∈ s, ∀ q ∈ s, Same p q := by
  obtain ⟨a⟩ := h.cube
  obtain ⟨x,hx⟩ := a.isolator c (blank n)
  refine ⟨x,univ.image a.wave,?_,?_,?_⟩
  · rw [card_image_of_injective _ (a.different c),card_univ]
    simp [Word]
  · intro p hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    exact ⟨by simp [Based,hx,scalar,blank,phase],a.thin b,a.expansion b⟩
  · intro p hp q hq
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    obtain ⟨d,_,rfl⟩ := mem_image.mp hq
    exact (readout (a.thin b) (a.thin d)).mpr ((a.same_norm b).trans (a.same_norm d).symm)

assert_kernel_only Pack.cube
assert_kernel_only Cube.same_norm
assert_kernel_only honeycomb_lower
end
end TetraStereo.Clar
