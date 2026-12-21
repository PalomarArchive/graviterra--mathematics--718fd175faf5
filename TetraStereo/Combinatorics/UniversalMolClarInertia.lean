module

public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import TetraStereo.KernelOnly

@[expose] public section

/-! # The missing-Y inertia mechanism

Use unnormalized Pauli coefficients. A real product projection fixes
all sites off a chosen set. On the chosen sites use a Y eigenbasis.
All calculations are in the resulting compression. -/
namespace TetraStereo.Clar.Inertia
open Finset
open scoped ComplexConjugate Classical
noncomputable section

inductive Letter | one | X | Y | Z deriving DecidableEq, Fintype
open Letter

def sign (b : Bool) : ℝ := if b then -1 else 1

/-- When the reference letter is the identity, either real axis may
be used. Here we choose Z. -/
def axis : Letter → Letter
  | one => Z
  | a => a

def diag (a : Letter) (b : Bool) (w : Letter) : ℝ :=
  if w = one then 1 else if w = axis a then sign b else 0

def contrast (a : Letter) (b : Bool) : ℝ := if a = one then 1 else sign b

theorem dual (a w : Letter) : (∑ b, contrast a b * diag a b w) =
    if w = a then 2 else 0 := by
  cases a <;> cases w <;> simp [contrast,diag,axis,sign] <;> norm_num

universe u
variable {J : Type u} [Fintype J] [DecidableEq J]
abbrev Table (J : Type*) := (J → Letter) → ℝ

def yset (a : J → Letter) := univ.filter fun j => a j = Y

def reading (D : Table J) (a : J → Letter) (b : J → Bool) :=
  ∑ w, D w * ∏ j, diag (a j) (b j) (w j)

theorem recover (D : Table J) (a : J → Letter) :
    (∑ b, (∏ j, contrast (a j) (b j)) * reading D a b) =
      D a * 2 ^ Fintype.card J := by
  unfold reading
  simp only [Finset.mul_sum]
  rw [sum_comm,sum_eq_single_of_mem a (mem_univ _)]
  · have e (w : J → Letter) :
        (∑ b : J → Bool, (∏ j, contrast (a j) (b j)) *
          (D w * ∏ j, diag (a j) (b j) (w j))) =
          D w * ∏ j, (if w j = a j then (2 : ℝ) else 0) := by
      simp_rw [← dual, Fintype.prod_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro b _
      rw [prod_mul_distrib,mul_left_comm]
    rw [e]
    simp
  · intro w _ ne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    have h : (∏ k, ∑ b : Bool, contrast (a k) b * diag (a k) b (w k)) = 0 :=
      prod_eq_zero (mem_univ j) (by rw [dual,ite_eq_right hj])
    rw [Fintype.prod_sum] at h
    rw [← mul_zero (D w), ← h,Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [prod_mul_distrib,mul_left_comm]

theorem witness {D : Table J} {a : J → Letter} (h : D a ≠ 0) :
    ∃ t, reading D a t ≠ 0 := by
  by_contra! no
  have k := recover D a
  simp [no,h] at k

/-- Off-diagonal matrix entries in the basis (1, ±i)/√2. -/
def localEntry (a : Letter) (t u v : Bool) (w : Letter) : ℂ :=
  if a ≠ Y then diag a t w else
  if u = v then diag Y u w else
  match w with
  | X => -Complex.I * sign u
  | Z => 1
  | _ => 0

def kernel (D : Table J) (a : J → Letter) (t u v : J → Bool) : ℂ :=
  ∑ w, (D w : ℂ) * ∏ j, localEntry (a j) (t j) (u j) (v j) (w j)

theorem kernel_sub (D B : Table J) (a : J → Letter) (t u v : J → Bool) :
    kernel (D - B) a t u v = kernel D a t u v - kernel B a t u v := by
  simp [kernel,sub_mul,sum_sub_distrib]

theorem term {a w : J → Letter} (h : (yset a).card ≤ (yset w).card)
    (t u v : J → Bool) :
    (∏ j, localEntry (a j) (t j) (u j) (v j) (w j)) =
    if ∀ i ∈ yset a, u i = v i then
      ((∏ i ∈ yset a, sign (u i) * sign (t i)) * ∏ j, diag (a j) (t j) (w j) : ℝ)
    else 0 := by
  by_cases sub : yset w ⊆ yset a
  · have eq := eq_of_subset_of_card_le sub h
    have same (j : J) : w j = Y ↔ a j = Y := by
      simpa [yset] using (show j ∈ yset w ↔ j ∈ yset a by rw [eq])
    split
    next e =>
      have wide : (∏ i ∈ yset a, sign (u i) * sign (t i)) =
          ∏ i, if a i = Y then sign (u i) * sign (t i) else 1 := by
        rw [yset,prod_filter]
      rw [wide,← prod_mul_distrib,Complex.ofReal_prod]
      apply prod_congr rfl
      intro j _
      by_cases k : a j = Y
      · have g := e j (by simp [yset,k])
        cases ht : t j <;> simp [localEntry,g,k,(same j).mpr k,diag,axis,sign]
      · simp [localEntry,k]
    next ne =>
      push Not at ne
      obtain ⟨i,hi,hne⟩ := ne
      have k := (mem_filter.mp hi).2
      exact prod_eq_zero (mem_univ i) (by simp [localEntry,k,hne,(same i).mpr k])
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp sub
    have k := (mem_filter.mp hi).2
    have ne : a i ≠ Y := fun e => hn (mem_filter.mpr ⟨mem_univ _,e⟩)
    have zero : diag (a i) (t i) (w i) = 0 := by
      cases ha : a i <;> simp_all [diag,axis]
    have za : (∏ j, diag (a j) (t j) (w j)) = 0 := prod_eq_zero (mem_univ i) zero
    have zb : (∏ j, localEntry (a j) (t j) (u j) (v j) (w j)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [localEntry,ne,zero])
    simp [za,zb]

theorem compressed {D : Table J} {a : J → Letter}
    (least : ∀ w, D w ≠ 0 → (yset a).card ≤ (yset w).card) (t u v : J → Bool) :
    kernel D a t u v =
      if ∀ i ∈ yset a, u i = v i then
        (((∏ i ∈ yset a, sign (u i) * sign (t i)) * reading D a t : ℝ) : ℂ)
      else 0 := by
  unfold kernel
  split
  next eq =>
    simp only [reading,Finset.mul_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro w _
    by_cases h : D w = 0
    · simp [h]
    rw [term (least w h),ite_eq_left eq]
    push_cast
    ring
  next ne =>
    apply sum_eq_zero
    intro w _
    by_cases h : D w = 0
    · simp [h]
    rw [term (least w h),ite_eq_right ne,Complex.ofReal_zero,mul_zero]


omit [Fintype J] in
theorem parity (S : Finset J) (t : J → Bool) (h : S.Nonempty)
    (val : ℝ) (nv : val ≠ 0) :
    ∃ (A : Type u) (_ : Fintype A) (f : A → J → Bool) (c : ℝ),
      Fintype.card A = 2^(S.card-1) ∧ 0 < c ∧
      (∀ i, (∏ j ∈ S, sign (f i j) * sign (t j)) * val = c) ∧
      ∀ i k, (∀ j ∈ S, f i j = f k j) → i = k := by
  obtain ⟨j,hj⟩ := h
  let R := S.erase j
  let A := ↥R → Bool
  let tail (i : A) (k : J) := if hk : k ∈ R then i ⟨k,hk⟩ else false
  let d (i : A) := ∏ k ∈ R, sign (tail i k) * sign (t k)
  have sd (i : A) : d i = 1 ∨ d i = -1 := by
    have h1 : d i * d i = 1 := by
      unfold d
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro k _
      cases tail i k <;> cases t k <;> norm_num [sign]
    exact (sq_eq_one_iff.mp (by rw [sq,h1]))
  have choose (i : A) : ∃ b, sign b * sign (t j) * d i * val = |val| := by
    rcases lt_or_gt_of_ne nv with e|e
    · rw [abs_of_neg e]; rcases sd i with he|he <;> cases ht : t j <;> simp [sign,he]
    · rw [abs_of_pos e]; rcases sd i with he|he <;> cases ht : t j <;> simp [sign,he]
  choose head hw using choose
  let f (i : A) (k : J) := if k = j then head i else tail i k
  refine ⟨A,inferInstance,f,|val|,?_,abs_pos.mpr nv,?_,?_⟩
  · simp [A,R,card_erase_of_mem hj]
  · intro i
    rw [← mul_prod_erase _ _ hj]
    have htail : (∏ k ∈ S.erase j, sign (f i k)*sign (t k)) = d i := by
      apply prod_congr rfl
      intro k hk
      simp [f,(mem_erase.mp hk).1]
    rw [htail]
    simpa only [f,ite_eq_left rfl] using hw i
  · intro i k e
    funext b
    obtain ⟨b,hb⟩ := b
    have hd := mem_erase.mp hb
    simpa [f,tail,hd.1,hb] using e b hd.2

/-- At minimum Y weight d, compression onto real probes off the support
and a fixed parity of Y eigenvectors on it yields a strictly positive
scalar times the identity of size 2^(d−1). Apply again to −D for the
opposite inertia index. -/
theorem positive_block {D : Table J} {m : ℕ} (nz : D ≠ 0)
    (miss : ∀ w, D w ≠ 0 → m+1 ≤ (yset w).card) :
    ∃ (a : J → Letter) (t : J → Bool) (A : Type u) (_ : Fintype A)
      (f : A → J → Bool) (c : ℝ), 2^m ≤ Fintype.card A ∧ 0 < c ∧
      ∀ i j, kernel D a t (f i) (f j) = if i = j then (c : ℂ) else 0 := by
  classical
  obtain ⟨w,hw⟩ := Function.ne_iff.mp nz
  obtain ⟨a,ha,least⟩ := (univ.filter (fun w => D w ≠ 0)).exists_min_image
    (fun w => (yset w).card) ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have he := (mem_filter.mp ha).2
  have high := miss a he
  obtain ⟨t,ht⟩ := witness he
  obtain ⟨A,fa,f,c,size,pos,e,inj⟩ := parity (yset a) t
    (card_pos.mp (by omega)) _ ht
  refine ⟨a,t,A,fa,f,c,?_,pos,?_⟩
  · rw [size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro i j
    rw [compressed (fun u hu => least u (mem_filter.mpr ⟨mem_univ _,hu⟩))]
    by_cases eq : i = j
    · subst j; simp [e]
    · rw [ite_eq_right eq, ite_eq_right (mt (inj i j) eq)]


section Rank
variable {A : Type*} [Fintype A] {r s : ℕ}

def gram (v : A → Fin r → ℂ) (i j : A) := ∑ k, conj (v i k) * v j k

def test (H : A → A → ℂ) (b : A → ℂ) := ∑ i, conj (b i) * ∑ j, b j * H i j

theorem test_gram (v : A → Fin r → ℂ) (b : A → ℂ) :
    test (gram v) b =
      ∑ k : Fin r, (Complex.normSq ((∑ i, b i • v i) k) : ℂ) := by
  simp only [test,gram,Finset.mul_sum]
  have swap (i : A) :
      ∑ j, ∑ k, conj (b i) * (b j * (conj (v i k) * v j k)) =
      ∑ k, ∑ j, conj (b i) * (b j * (conj (v i k) * v j k)) := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [Complex.normSq_eq_conj_mul_self,Finset.sum_apply,map_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem gram_bound (v : A → Fin r → ℂ) (w : A → Fin s → ℂ)
    (c : ℝ) (pos : 0 < c)
    (e : ∀ i j, gram v i j - gram w i j = if i = j then (c : ℂ) else 0) :
    Fintype.card A ≤ r := by
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro b hb i
    have e1 : test (gram v) b = 0 := by rw [test_gram,hb]; simp
    have e2 : 0 ≤ (test (gram w) b).re := by
      rw [test_gram,Complex.re_sum]
      exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have e3 : test (gram v) b - test (gram w) b =
        ((∑ j, Complex.normSq (b j) * c : ℝ) : ℂ) := by
      rw [test,test,← sum_sub_distrib,Complex.ofReal_sum]
      apply sum_congr rfl
      intro j _
      rw [← mul_sub,← sum_sub_distrib]
      simp_rw [← mul_sub, e]
      rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ ne => by simp [Ne.symm ne])]
      simp [Complex.normSq_eq_conj_mul_self,mul_assoc]
    by_contra ne
    have pos' : 0 < ∑ j, Complex.normSq (b j)*c :=
      sum_pos' (fun j _ => mul_nonneg (Complex.normSq_nonneg _) pos.le)
        ⟨i,mem_univ _,mul_pos (Complex.normSq_pos.mpr ne) pos⟩
    have re := congrArg Complex.re e3
    rw [e1,zero_sub,Complex.neg_re,Complex.ofReal_re] at re
    exact pos'.not_ge (re ▸ neg_nonpos.mpr e2)
  simpa using hv.fintype_card_le_finrank

/-- Every indicated compression admits a Gram factor with this many
columns. Different compressions may have different factors. -/
def RankBound (D : Table J) (r : ℕ) : Prop :=
  ∀ a t, ∃ v : (J → Bool) → Fin r → ℂ, ∀ u w, kernel D a t u w = gram v u w

theorem distinct_rank {D B : Table J} {m : ℕ} (hd : RankBound D r) (hb : RankBound B s)
    (agree : ∀ w, (yset w).card ≤ m → D w = B w) (ne : D ≠ B) : 2^m ≤ r := by
  have miss (w) (hw : (D-B) w ≠ 0) : m+1 ≤ (yset w).card := by
    by_contra! h
    exact hw (sub_eq_zero.mpr (agree w (by omega)))
  obtain ⟨a,t,A,hA,f,c,le,pos,e⟩ := positive_block (sub_ne_zero.mpr ne) miss
  obtain ⟨v,hv⟩ := hd a t
  obtain ⟨w,hw⟩ := hb a t
  apply le.trans (gram_bound (v ∘ f) (w ∘ f) c pos ?_)
  intro i j
  have eq := e i j
  rw [kernel_sub,hv,hw] at eq
  exact eq

theorem strict {D B : Table J} {m : ℕ} (hd : RankBound D r) (hb : RankBound B s)
    (agree : ∀ w, (yset w).card ≤ m → D w = B w)
    (small : r < 2^m) : D = B := by
  by_contra ne
  exact small.not_ge (distinct_rank hd hb agree ne)

def cost (w : J → Letter) : ℕ :=
  2 * (univ.filter fun i => w i ≠ one).card + (yset w).card

theorem weighted {D B : Table J} (hd : RankBound D r) (hb : RankBound B s)
    (agree : ∀ w, cost w ≤ 2 * Fintype.card J +
      min (Fintype.card J) (1 + Nat.log 2 r) → D w = B w) : D = B := by
  apply strict (m := 1 + Nat.log 2 r) hd hb
  · intro w h
    apply agree
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_univ _)) (le_min (card_le_univ _) h)
  · rw [add_comm]
    exact Nat.lt_pow_succ_log_self (by decide) r

end Rank
assert_kernel_only compressed
assert_kernel_only positive_block
assert_kernel_only gram_bound
assert_kernel_only strict
assert_kernel_only weighted
end
end TetraStereo.Clar.Inertia
