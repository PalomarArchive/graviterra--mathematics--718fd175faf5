module

public import TetraStereo.Combinatorics.UniversalMolClarInertia
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # Sharp logical threshold for the costs 0,2,3,2

The lower example starts with two cat states. Adding a Y site and
correlating its two signs with the two old states doubles the rank
budget and increases the first detectable cost by three.
-/
namespace TetraStereo.Clar.Inertia
open Finset Letter
open scoped ComplexConjugate
noncomputable section

def ket (j : Bool) (a : Letter) (t u : Bool) : ℂ :=
  match a with
  | X => if j then sign t else 1
  | Y => if j then Complex.I * sign u else 1
  | _ => if t = j then Real.sqrt 2 else 0

def entry (j k : Bool) (w : Letter) : ℂ :=
  match w with
  | one => if j = k then 1 else 0
  | X => if j = k then 0 else 1
  | Y => if j = k then 0 else -Complex.I * sign j
  | Z => if j = k then sign j else 0

theorem letter_sum (f : Letter → ℂ) : ∑ w, f w = f one + f X + f Y + f Z := by
  rw [show (univ : Finset Letter) = {one,X,Y,Z} by decide]
  simp [add_assoc]

theorem local_transform (j k : Bool) (a : Letter) (t u v : Bool) :
    ∑ w, entry j k w * localEntry a t u v w =
      conj (ket k a t u) * ket j a t v := by
  have e : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [letter_sum]
  cases a <;> cases j <;> cases k <;> cases t <;> cases u <;> cases v <;>
    simp [entry,localEntry,ket,diag,axis,sign,e,Complex.I_mul_I] <;> ring

variable {J : Type*} [Fintype J] [DecidableEq J]
def basis (j k : Bool) (w : J → Letter) := ∏ i, entry j k (w i)
def value (j : Bool) (a : J → Letter) (t u : J → Bool) := ∏ i, ket j (a i) (t i) (u i)

theorem transform (j k : Bool) (a : J → Letter) (t u v : J → Bool) :
    ∑ w, basis j k w * ∏ i, localEntry (a i) (t i) (u i) (v i) (w i) =
      conj (value k a t u) * value j a t v := by
  simp only [basis,value,map_prod,← prod_mul_distrib]
  simp_rw [← local_transform]
  rw [Fintype.prod_sum]

def catC (z : ℂ) (w : J → Letter) : ℂ :=
  basis false false w + basis true true w + z*basis false true w + conj z*basis true false w

def cat (z : ℂ) : Table J := fun w => (catC z w).re

omit [DecidableEq J] in
theorem cat_real (z : ℂ) (w : J → Letter) : (cat z w : ℂ) = catC z w := by
  have h (j k : Bool) : conj (basis j k w) = basis k j w := by
    rw [basis,map_prod,basis]
    apply prod_congr rfl
    intro i _
    cases j <;> cases k <;> cases w i <;> simp [entry,sign]
  have e : conj (catC z w) = catC z w := by
    simp only [catC,map_add,map_mul,h,starRingEnd_apply,star_star]
    ring
  apply Complex.ext
  · simp [cat]
  · have t := congrArg Complex.im e
    rw [Complex.conj_im] at t
    simp only [Complex.ofReal_im]
    linarith

theorem cat_rank (z : ℂ) (hz : z * conj z = 1) : RankBound (J := J) (cat z) 1 := by
  intro a t
  refine ⟨fun u _ => value false a t u + conj z * value true a t u,?_⟩
  intro u v
  simp only [kernel,cat_real,catC,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,
    transform,gram,Fin.sum_univ_one,map_add,map_mul,starRingEnd_apply,star_star]
  have h : z * star z = 1 := hz
  linear_combination -(star (value true a t u) * value true a t v) * h

def pair (s : Bool) : Table J := cat (Complex.I * sign s)

theorem pair_rank (s : Bool) : RankBound (J := J) (pair s) 1 := by
  apply cat_rank
  cases s <;> simp [sign,Complex.I_mul_I]

omit [DecidableEq J] in
theorem pair_cost (w : J → Letter) (ne : pair false w ≠ pair true w) :
    2 * Fintype.card J + 1 ≤ cost w := by
  have h (i : J) : w i ≠ one ∧ w i ≠ Z := by
    by_contra! e
    have d : w i = one ∨ w i = Z := or_iff_not_imp_left.mpr e
    have zero (j : Bool) : basis j (!j) w = 0 := by
      apply prod_eq_zero (mem_univ i)
      cases j <;> rcases d with t|t <;> simp [entry,t]
    exact ne (by simp [pair,cat,catC,show basis false true w = 0 from zero false,
      show basis true false w = 0 from zero true])
  have has : ∃ i, w i = Y := by
    by_contra! e
    have all (i : J) : w i = X := by
      have f := h i
      have d := e i
      cases hi : w i <;> simp_all
    exact ne (by simp [pair,cat,catC,basis,all,entry,sign])
  obtain ⟨i,hi⟩ := has
  have pos : 0 < (yset w).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have full : (univ.filter fun i => w i ≠ one) = univ :=
    filter_true_of_mem fun j _ => (h j).1
  rw [cost,full,card_univ]
  omega


variable {m r : ℕ}

theorem pair_diff : (pair false : Table (Fin (m+1))) ≠ pair true := by
  intro e
  have h := congrFun e (Fin.cons Y (fun _ => X))
  norm_num [pair,cat,catC,basis,Fin.prod_univ_succ,entry,sign] at h

def pol (s : Bool) (w : Letter) : ℝ :=
  if w = one then 1 else if w = Y then sign s else 0

def mag (s : Bool) (a : Letter) (u : Bool) : ℂ :=
  if a = Y then if u = s then Real.sqrt 2 else 0 else 1

theorem pol_transform (s : Bool) (a : Letter) (t u v : Bool) :
    (∑ w, (pol s w : ℂ) * localEntry a t u v w) =
      conj (mag s a u) * mag s a v := by
  have e : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [letter_sum]
  cases a <;> cases s <;> cases u <;> cases v <;>
    simp [pol,mag,localEntry,diag,axis,sign,e] <;> ring

def prepend (s : Bool) (D : Table (Fin m)) : Table (Fin (m+1)) :=
  fun w => pol s (w 0) * D (Fin.tail w)

theorem prepend_rank {D : Table (Fin m)} (h : RankBound D r) (s : Bool) :
    RankBound (prepend s D) r := by
  intro a t
  obtain ⟨f,hf⟩ := h (Fin.tail a) (Fin.tail t)
  refine ⟨fun u k => mag s (a 0) (u 0) * f (Fin.tail u) k,?_⟩
  intro u v
  have factor : kernel (prepend s D) a t u v =
      (conj (mag s (a 0) (u 0)) * mag s (a 0) (v 0)) *
      kernel D (Fin.tail a) (Fin.tail t) (Fin.tail u) (Fin.tail v) := by
    rw [kernel,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Letter)),
      Fintype.sum_prod_type,← pol_transform s _ (t 0),Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [kernel,Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,prepend,Fin.cons_zero,
      Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_succ,Complex.ofReal_mul]
    simp only [Fin.tail]
    ring
  rw [factor,hf,gram,gram,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [map_mul]
  ring

theorem rank_add {D B : Table J} (hd : RankBound D r) (hb : RankBound B r) :
    RankBound (D+B) (r+r) := by
  intro a t
  obtain ⟨v,hv⟩ := hd a t
  obtain ⟨w,hw⟩ := hb a t
  refine ⟨fun u i => Sum.elim (v u) (w u) (finSumFinEquiv.symm i), ?_⟩
  intro u z
  have e : kernel (D+B) a t u z = kernel D a t u z + kernel B a t u z := by
    simp [kernel,add_mul,sum_add_distrib]
  rw [e,hv,hw,gram,gram,gram,← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

def extendPair (D B : Table (Fin m)) := prepend false D + prepend true B

theorem extend_cost (w : Fin (m+1) → Letter) (h : w 0 = Y) :
    cost w = cost (Fin.tail w) + 3 := by
  have e (p : Letter → Prop) [DecidablePred p] (hp : p Y) :
      (univ.filter fun i => p (w i)).card =
        1 + (univ.filter fun i => p (Fin.tail w i)).card := by
    simp only [Finset.card_filter,Fin.sum_univ_succ,h,ite_eq_left hp]
    rfl
  rw [cost,cost,yset,yset,e (fun l => l ≠ one) (by decide), e (fun l => l = Y) rfl]
  omega

def Obstruction (k r t : ℕ) := ∃ D B : Table (Fin k), RankBound D r ∧ RankBound B r ∧
  D ≠ B ∧ (∀ w, cost w < t → D w = B w)

theorem grow {t : ℕ} (h : Obstruction m r t) : Obstruction (m+1) (r+r) (t+3) := by
  obtain ⟨D,B,hd,hb,ne,eq⟩ := h
  refine ⟨extendPair D B,extendPair B D,rank_add (prepend_rank hd _) (prepend_rank hb _),
    rank_add (prepend_rank hb _) (prepend_rank hd _),?_,?_⟩
  · intro e
    apply ne
    funext w
    have ew := congrFun e (Fin.cons Y w)
    simp [extendPair,prepend,pol,sign] at ew
    linarith
  · intro w hw
    by_cases e : w 0 = Y
    · rw [extend_cost w e] at hw
      simp [extendPair,prepend,eq _ (by omega : cost (Fin.tail w) < t)]
    · simp [extendPair,prepend,pol,e,add_comm]

theorem lower (m d : ℕ) : Obstruction (m+1+d) (2^d) (2*(m+1+d)+(d+1)) := by
  induction d with
  | zero =>
    refine ⟨pair false,pair true,pair_rank _,pair_rank _,pair_diff,?_⟩
    intro w hw
    by_contra h
    have he := pair_cost w h
    rw [Fintype.card_fin] at he
    omega
  | succ d ih =>
    rw [pow_succ,mul_two,show 2*(m+1+(d+1))+(d+1+1) = 2*(m+1+d)+(d+1)+3 by omega]
    exact grow ih


def order (k r : ℕ) := 2*k + min k (1 + Nat.log 2 r)

/-- Exact logical moment threshold with local costs X,Z = 2 and Y = 3.
RankBound concerns the specified Gram factorizations. The physical
six-site representation and leakage argument are separate inputs. -/
theorem threshold (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (∀ D B : Table (Fin k), ∀ i j : ℕ, i ≤ r → RankBound D i → RankBound B j →
      (∀ w, cost w ≤ order k r → D w = B w) → D = B) ∧
    ∃ i ≤ r, Obstruction k i (order k r) := by
  constructor
  · intro D B i j hi hd hb eq
    apply strict (m := 1 + Nat.log 2 r) hd hb
    · intro w hw
      apply eq
      have st := card_le_univ (univ.filter fun t => w t ≠ one)
      have yt := card_le_univ (yset w)
      rw [Fintype.card_fin] at st yt
      exact Nat.add_le_add (Nat.mul_le_mul_left _ st) (le_min yt hw)
    · rw [add_comm]
      exact hi.trans_lt (Nat.lt_pow_succ_log_self (by decide) r)
  · let d := min (k-1) (Nat.log 2 r)
    have le : 2^d ≤ r := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (min_le_right _ _)).trans (Nat.pow_log_le_self 2 (by omega))
    refine ⟨2^d,le,?_⟩
    have h := lower (k-1-d) d
    have e : k-1-d+1+d = k := by unfold d; omega
    rw [e] at h
    have t : order k r = 2*k+(d+1) := by unfold order d; omega
    rwa [t]

assert_kernel_only cat_rank
assert_kernel_only grow
assert_kernel_only lower
assert_kernel_only threshold
end
end TetraStereo.Clar.Inertia
