module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

set_option linter.deprecated false
set_option linter.style.haveILetI false

/- From ShapeCells.lean -/
/-!
# Adjacent rays at a finite budget

By adding the endpoint vectors we obtain a new affordable ray or a
certificate that every interior word is too expensive.
-/

noncomputable section

namespace Replication.Shape

/-- Prices are positive and both singleton probes are available. -/
structure Budget where
  u : ℕ
  v : ℕ
  n : ℕ
  hu : 0 < u
  hv : 0 < v
  fu : u ≤ n
  fv : v ≤ n

/-- Adjacent rays at the given budget. -/
structure Cell (t : Budget) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hd : 0 < d
  det : a * d = b * c + 1
  left : t.u * a + t.v * b ≤ t.n
  right : t.u * c + t.v * d ≤ t.n
  outside : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)

variable {t : Budget}

def Cell.Contains (s : Cell t) (x y : ℝ) : Prop :=
  s.b * x ≤ s.a * y ∧ s.c * y ≤ s.d * x

private theorem refine_cell {x y : ℝ} (k a b c d : ℕ)
    (ha : 0 < a) (hd : 0 < d) (det : a * d = b * c + 1)
    (left : t.u * a + t.v * b ≤ t.n) (right : t.u * c + t.v * d ≤ t.n)
    (lo : b * x ≤ a * y) (hi : c * y ≤ d * x)
    (hk : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d) + k) :
    ∃ s : Cell t, s.Contains x y := by
  induction k generalizing a b c d with
  | zero => exact ⟨⟨a,b,c,d,ha,hd,det,left,right,by omega⟩, lo, hi⟩
  | succ k ih =>
    by_cases done : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)
    · exact ⟨⟨a,b,c,d,ha,hd,det,left,right,done⟩, lo, hi⟩
    have mid : t.u * (a+c) + t.v * (b+d) ≤ t.n := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rcases le_total (((b+d : ℕ) : ℝ) * x) (((a+c : ℕ) : ℝ) * y) with h|h
    · refine ih (a+c) (b+d) c d (by omega) hd ?_ mid right h hi ?_
      · rw [Nat.add_mul, Nat.add_mul, det, Nat.mul_comm d]
        omega
      · have hpos := Nat.mul_pos t.hv hd
        rw [Nat.mul_add, Nat.mul_add]
        omega
    · refine ih a b (a+c) (b+d) ha (by omega) ?_ left mid lo h ?_
      · rw [Nat.mul_add, Nat.mul_add, det, Nat.mul_comm a b]
        omega
      · have hpos := Nat.mul_pos t.hu ha
        rw [Nat.mul_add, Nat.mul_add]
        omega

/-- The cells cover every nonnegative real direction, including their boundaries. -/
theorem cover (t : Budget) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ s : Cell t, s.Contains x y := by
  apply refine_cell (x := x) (y := y) (t.n+1) 1 0 0 1 (by decide) (by decide)
    (by decide) (by simpa using t.fu) (by simpa using t.fv)
  · simpa using hy
  · simpa using hx
  · omega

/-- Every strict interior word costs at least the sum of the two endpoint costs. -/
theorem Cell.excludes (s : Cell t) (m n : ℕ) (hm : t.u * m + t.v * n ≤ t.n) :
    s.a * n ≤ s.b * m ∨ s.d * m ≤ s.c * n := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have mx : s.a + s.c ≤ m := by
    have h₃ := Nat.mul_le_mul_left s.a (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.c (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * m) s.det
    nlinarith only [h₃, h₄, h₅]
  have ny : s.b + s.d ≤ n := by
    have h₃ := Nat.mul_le_mul_left s.b (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.d (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * n) s.det
    nlinarith only [h₃, h₄, h₅]
  have h₆ := Nat.mul_le_mul_left t.u mx
  have h₇ := Nat.mul_le_mul_left t.v ny
  rw [Nat.mul_add] at h₆ h₇
  have := s.outside
  omega

#print axioms cover
#print axioms Cell.excludes
end Replication.Shape
end

/- From GraphBlocks.lean -/
/-!
# Integer solutions of the graph margin equations

Opposite losses form unimodular pairs. Each genuine two-way interaction
takes more than half of both row budgets. Eliminating this matching
leaves integer linear combinations, even when the original losses are fractional.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

/-- The loss on the first vertex is a/b and that on the second is c/d. -/
def Cell (l k : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < b ∧ 0 < d ∧ b*d = a*c+1 ∧ l*b = a ∧ k*d = c

theorem Cell.swap {l k : ℝ} (h : Cell l k) : Cell k l := by
  obtain ⟨a,b,c,d,hb,hd,he,hl,hk⟩ := h
  exact ⟨c,d,a,b,hd,hb,by rw [mul_comm, he, mul_comm a],hk,hl⟩

theorem Cell.nn {l k : ℝ} (h : Cell l k) : 0 ≤ l := by
  obtain ⟨a,b,c,d,hb,_,_,hl,_⟩ := h
  exact nonneg_of_mul_nonneg_left (by rw [hl]; positivity) (by exact_mod_cast hb)

theorem Cell.whole {l : ℝ} (h : Cell l 0) : ∃ n : ℕ, l = n := by
  obtain ⟨a,b,c,d,_,_,he,hl,hk⟩ := h
  have hc : c = 0 := by simpa using hk.symm
  have hb : b = 1 := (show b = 1 ∧ d = 1 by simpa [hc] using he).1
  exact ⟨a, by simpa [hb] using hl⟩

theorem Cell.half {l k : ℝ} (h : Cell l k) (hl : 0 < l) (hk : 0 < k) :
    1 ≤ 2*l*k := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  have hbd : 0 < (b:ℝ)*d := by positivity
  have ha : 0 < (a:ℝ) := by rw [← ea]; positivity
  have hc : 0 < (c:ℝ) := by rw [← ec]; positivity
  have hac : 1 ≤ (a:ℝ)*c := by
    have u : 0 < a := by exact_mod_cast ha
    have v : 0 < c := by exact_mod_cast hc
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos u v).ne'
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ hbd
  calc
    _ = (a:ℝ)*c+1 := by rw [one_mul, e]
    _ ≤ 2*(a:ℝ)*c := by linarith
    _ = _ := by rw [← ea, ← ec]; ring

/-- The first row of the inverse has natural number entries. -/
theorem Cell.inverse {l k : ℝ} (h : Cell l k) :
    ∃ p q : ℕ, 0 < p ∧ ∀ x y : ℝ, x = p*(x-l*y) + q*(y-k*x) := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  refine ⟨b*d,a*d,Nat.mul_pos hb hd,fun x y => ?_⟩
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  push_cast
  linear_combination -x*e + (d:ℝ)*y*ea + (a:ℝ)*x*ec

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {x : I → ℝ}

def step (L : I → I → ℝ) (x : I → ℝ) (i : I) := 1 + ∑ j, L i j * x j

def Mixed (L : I → I → ℝ) (i j : I) := 0 < L i j ∧ 0 < L j i

lemma step_mono (h : ∀ i j, Cell (L i j) (L j i)) : Monotone (step L) := by
  intro a b hab i
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h i j).nn)

lemma fixed_below (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ step L y = y := by
  letI : Fact (0 ≤ x) := ⟨hx⟩
  let F : Set.Icc (0 : I → ℝ) x →o Set.Icc (0 : I → ℝ) x :=
    { toFun := fun z => ⟨step L z, fun i => add_nonneg zero_le_one
        (sum_nonneg fun j _ => mul_nonneg (h i j).nn (z.2.1 j)),
        (step_mono h z.2.2).trans hs⟩
      monotone' := fun _ _ hab => step_mono h hab }
  exact ⟨F.lfp, F.lfp.2.1, F.lfp.2.2, congrArg Subtype.val F.map_lfp⟩

lemma mixed_large (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j : I} (hm : Mixed L i j) : x i < 2 * (L i j * x j) := by
  have hj := single_le_sum (s := univ) (f := fun k => L j k * x k)
    (fun k _ => mul_nonneg (h j k).nn (hx k)) (mem_univ i)
  have hj' : L j i * x i < x j := by linarith [show 1 + ∑ k, L j k * x k ≤ x j from hs j]
  have hhalf := (h i j).half hm.1 hm.2
  linarith [mul_le_mul_of_nonneg_right hhalf (hx i), mul_lt_mul_of_pos_left hj' hm.1]

/-- Two-way edges form a matching. -/
theorem matching (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j k : I} (hj : Mixed L i j) (hk : Mixed L i k) : j = k := by
  classical
  by_contra bad
  have z := sum_le_sum_of_subset_of_nonneg (f := fun r => L i r * x r)
    (subset_univ ({j,k} : Finset I)) (fun r _ _ => mul_nonneg (h i r).nn (hx r))
  rw [sum_pair bad] at z
  linarith [mixed_large h hx hs hj, mixed_large h hx hs hk,
    show 1 + ∑ r, L i r * x r ≤ x i from hs i]

omit [Fintype I] in
private lemma round_outside (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    {r : ℝ} (hr : r < 1) (hl : ∀ i, r * x i ≤ (⌊x i⌋₊:ℝ))
    (i : I) (s : Finset I) (hu : ∀ j ∈ s, ¬ Mixed L i j) :
    ∃ n : ℕ, r * (1 + ∑ j ∈ s, L i j * x j) < n ∧
      (n:ℝ) ≤ 1 + ∑ j ∈ s, L i j * x j := by
  have whole (j : I) (hj : j ∈ s) : ∃ m : ℕ, L i j = m := by
    rcases (h i j).nn.eq_or_lt with e|e
    · exact ⟨0, by simpa using e.symm⟩
    have z : L j i = 0 := le_antisymm (le_of_not_gt fun w => hu j hj ⟨e,w⟩) (h j i).nn
    exact Cell.whole (z ▸ h i j)
  choose! m hm using whole
  refine ⟨1 + ∑ j ∈ s, m j * ⌊x j⌋₊, ?_, ?_⟩
  · push_cast
    rw [mul_add, mul_one, mul_sum]
    apply add_lt_add_of_lt_of_le hr
    apply sum_le_sum
    intro j hj
    rw [hm j hj, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl j) (by positivity)
  · push_cast
    apply add_le_add le_rfl
    apply sum_le_sum
    intro j hj
    rw [hm j hj]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (hx j)) (by positivity)

private lemma improve (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x = x) {r : ℝ} (hr : r < 1) (hl : ∀ i, r * x i ≤ (⌊x i⌋₊:ℝ))
    (i : I) : ∃ n : ℕ, r * x i < n ∧ (n:ℝ) ≤ x i := by
  classical
  have outer (u v : I) (hm : Mixed L u v) :
      ∃ n : ℕ, r * (x u - L u v * x v) < n ∧ (n:ℝ) ≤ x u - L u v * x v := by
    have z : x u - L u v * x v = 1 + ∑ j ∈ univ.erase v, L u j * x j := by
      have e := congrFun hs u
      unfold step at e
      rw [← add_sum_erase _ _ (mem_univ v)] at e
      linarith
    rw [z]
    exact round_outside h hx hr hl _ _ fun j hj hu =>
      (mem_erase.mp hj).1 (matching h hx hs.le hu hm)
  by_cases hm : ∃ j, Mixed L i j
  · obtain ⟨j,hj⟩ := hm
    obtain ⟨n,hn,bn⟩ := outer i j hj
    obtain ⟨m,hm,bm⟩ := outer j i ⟨hj.2,hj.1⟩
    obtain ⟨p,q,hp,eq⟩ := (h i j).inverse
    refine ⟨p*n+q*m, ?_, ?_⟩
    · push_cast
      calc
        _ = (p:ℝ)*(r*(x i-L i j*x j)) + (q:ℝ)*(r*(x j-L j i*x i)) := by
          linear_combination r * eq (x i) (x j)
        _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hn (by positivity))
          (mul_le_mul_of_nonneg_left hm.le (by positivity))
    · push_cast
      exact (add_le_add (mul_le_mul_of_nonneg_left bn (Nat.cast_nonneg p))
        (mul_le_mul_of_nonneg_left bm (Nat.cast_nonneg q))).trans_eq (eq _ _).symm
  · have H := round_outside h hx hr hl i univ fun j _ hj => hm ⟨j,hj⟩
    change ∃ n : ℕ, r * step L x i < n ∧ (n:ℝ) ≤ step L x i at H
    rwa [hs] at H

/-- Every feasible real upper bound contains an exact integer fixed point. -/
theorem integral (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ n : I → ℕ, (∀ i, (n i:ℝ) ≤ x i) ∧ step L (fun i => (n i:ℝ)) = fun i => (n i:ℝ) := by
  classical
  obtain ⟨y,hy,hyx,he⟩ := fixed_below h hx hs
  have hp (i : I) : 0 < y i := by
    have hi := congrFun he i
    rw [← hi]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => mul_nonneg (h i j).nn (hy j))
  refine ⟨fun i => ⌊y i⌋₊, fun i => (Nat.floor_le (hy i)).trans (hyx i), ?_⟩
  have eq : (fun i => (⌊y i⌋₊ : ℝ)) = y := by
    funext a
    apply le_antisymm (Nat.floor_le (hy a))
    by_contra! bad
    let f := fun i => (⌊y i⌋₊:ℝ) / y i
    obtain ⟨i,_,hi⟩ := exists_min_image univ f ⟨a,mem_univ _⟩
    have hr : f i < 1 := (hi a (mem_univ a)).trans_lt ((div_lt_one (hp a)).mpr bad)
    have hl (j) := (le_div_iff₀ (hp j)).mp (hi j (mem_univ j))
    obtain ⟨n,hn,bn⟩ := improve h hy he hr hl i
    have z : (n:ℝ) ≤ ⌊y i⌋₊ := by exact_mod_cast Nat.le_floor bn
    exact (hn.trans_le z).ne (div_mul_cancel₀ _ (hp i).ne')
  rw [eq, he]

#print axioms Cell.inverse
#print axioms matching
#print axioms integral
end Replication.GraphMargin
end

/- From GraphEdges.lean -/
/-!
# From short-word obstructions to finitely many pairs of losses

The two probes corresponding to an edge admit an open interval of winning
ratios. It lies in one of the cells of the two-probe budget. Enlarging
the interval to this cell preserves every prohibited word.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

def budget (q : ℕ) : Shape.Budget := ⟨1,1,q+1,one_pos,one_pos,by omega,by omega⟩

def Blocks (q : ℕ) (l k : ℝ) : Prop :=
  ∀ m n : ℕ, m+n ≤ q+1 → (m:ℝ) ≤ l*n ∨ (n:ℝ) ≤ k*m

/-- Ordered as (count on the second vertex, count on the first). -/
def Pattern (q : ℕ) (l k : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c

theorem Pattern.cell {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Cell l k := by
  obtain ⟨s,hl,hk⟩ := h
  exact ⟨s.b,s.a,s.c,s.d,s.ha,s.hd,s.det,hl,hk⟩

theorem Pattern.swap {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Pattern q k l := by
  obtain ⟨s,hl,hk⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  exact ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm, s.det, mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl⟩

theorem Pattern.blocks {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Blocks q l k := by
  obtain ⟨s,hl,hk⟩ := h
  intro m n hm
  rcases s.excludes n m (by simpa [budget,add_comm] using hm) with e|e
  · left
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.a by exact_mod_cast s.ha)
    have z : (s.a:ℝ)*m ≤ (s.b:ℝ)*n := by exact_mod_cast e
    rw [← hl] at z
    linarith
  · right
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.d by exact_mod_cast s.hd)
    have z : (s.d:ℝ)*n ≤ (s.c:ℝ)*m := by exact_mod_cast e
    rw [← hk] at z
    linarith

theorem pure (q : ℕ) : Pattern q q 0 := by
  refine ⟨⟨1,q,0,1,by decide,by decide,by simp,?_,?_,?_⟩,by simp,by simp⟩ <;>
    simp only [budget, one_mul] <;> omega

theorem refine_pair {q : ℕ} {l k x y : ℝ} (hb : Blocks q l k)
    (hx : 0 < x) (hy : 0 < y) (hl : l*y < x) (hk : k*x < y) :
    ∃ u v, Pattern q u v ∧ u ≤ l ∧ v ≤ k := by
  obtain ⟨s,h₁,h₂⟩ := Shape.cover (budget q) hy.le hx.le
  have ha : (0:ℝ) < s.a := by exact_mod_cast s.ha
  have hd : (0:ℝ) < s.d := by exact_mod_cast s.hd
  refine ⟨(s.b:ℝ)/s.a,(s.c:ℝ)/s.d,
    ⟨s,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hd.ne'⟩, (div_le_iff₀ ha).mpr ?_,
    (div_le_iff₀ hd).mpr ?_⟩
  · rcases hb s.b s.a (by simpa [budget,add_comm] using s.left) with w|w
    · exact w
    · have pb : 0 < (s.b:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact ha.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hx.le, mul_lt_mul_of_pos_right hk pb]
  · rcases hb s.d s.c (by simpa [budget,add_comm] using s.right) with w|w
    · have pc : 0 < (s.c:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact hd.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hy.le, mul_lt_mul_of_pos_right hl pc]
    · exact w

variable {I : Type*} [Fintype I]

/-- q + 1 is the maximum prohibited length. Zero encodes a nonedge. -/
structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

def Form (G : Graph I) (L : I → I → ℝ) : Prop :=
  (∀ i, L i i = 0) ∧ ∀ i j, Pattern (G.q i j) (L i j) (L j i)

theorem refine_table (G : Graph I) (U : I → I → ℝ) (x : I → ℝ)
    (hn : ∀ i j, 0 ≤ U i j) (hs : step U x ≤ x) (hx : 0 ≤ x)
    (hb : ∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) :
    ∃ L, Form G L ∧ step L x ≤ x := by
  have strict (i j : I) : U i j * x j < x i := by
    have e := single_le_sum (s := univ) (f := fun r => U i r * x r)
      (fun r _ => mul_nonneg (hn i r) (hx r)) (mem_univ j)
    linarith [show 1 + ∑ r, U i r * x r ≤ x i from hs i]
  have hp (i : I) : 0 < x i := lt_of_le_of_lt (mul_nonneg (hn i i) (hx i)) (strict i i)
  have get (i j : I) :
      ∃ u v, Pattern (G.q i j) u v ∧ u ≤ U i j ∧ v ≤ U j i := by
    by_cases he : i = j
    · subst j
      exact ⟨0,0,by simpa [G.diag] using pure 0, hn i i,hn i i⟩
    exact refine_pair (hb i j he) (hp i) (hp j) (strict i j) (strict j i)
  choose u v hv using get
  let f := Fintype.equivFin I
  let L := fun i j => if f i < f j then u i j else if f j < f i then v j i else 0
  have diag (i) : L i i = 0 := by simp [L]
  have forward (i j : I) (e : f i < f j) : Pattern (G.q i j) (L i j) (L j i) := by
    simpa [L,e,not_lt.mpr e.le] using (hv i j).1
  refine ⟨L,⟨diag, ?_⟩, ?_⟩
  · intro i j
    rcases lt_trichotomy (f i) (f j) with a|a|a
    · exact forward i j a
    · have z := f.injective a
      subst j
      simpa [G.diag,diag] using pure 0
    · rw [G.symm]
      exact (forward j i a).swap
  · intro i
    refine le_trans (add_le_add le_rfl (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (show L i j ≤ U i j from ?_) (hx j))) (hs i)
    unfold L
    split
    · exact (hv i j).2.1
    split
    · exact (hv j i).2.2
    · exact hn i j

#print axioms Pattern.blocks
#print axioms refine_pair
#print axioms refine_table
end Replication.GraphMargin
end

/- From GraphOrder.lean -/
/-!
# Orders and weighted paths

Each edge points from the earlier to the later vertex. The natural
recursion counts paths ending at a vertex, including its singleton
path. Extending a path along an edge multiplies its weight by the
edge's own forbidden length minus one.
-/

noncomputable section
namespace Replication.GraphMargin
open Finset

universe u
variable {I : Type u} [Fintype I]

omit [Fintype I] in
def ordered (G : Graph I) (f : I → ℕ) (i j : I) : ℝ :=
  if f j < f i then G.q i j else 0

omit [Fintype I] in
theorem order_form (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    Form G (ordered G f) := by
  refine ⟨fun i => by simp [ordered], fun i j => ?_⟩
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simpa [ordered, h, not_lt.mpr h.le] using pure (G.q i j)
  · obtain rfl := hf h
    simpa [ordered, G.diag] using pure 0
  · rw [G.symm]
    simpa [ordered, h, not_lt.mpr h.le] using (pure (G.q j i)).swap

/-- Path weight by last vertex. The term 1 counts the singleton path. -/
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i

theorem paths_fixed (G : Graph I) (f : I → ℕ) :
    step (ordered G f) (fun i => (paths G f i : ℝ)) = fun i => (paths G f i : ℝ) := by
  funext i
  unfold step
  conv_rhs => rw [paths]
  push_cast
  apply congrArg (1 + ·)
  apply sum_congr rfl
  intro j _
  by_cases h : f j < f i <;> simp [ordered, h]

theorem order_feasible (G : Graph I) (f : I → ℕ) (_hf : Function.Injective f) :
    ∃ n : I → ℕ, step (ordered G f) (fun i => (n i:ℝ)) = fun i => (n i:ℝ) :=
  ⟨paths G f, paths_fixed G f⟩

/-- The triangular equations determine all real coordinates, without sign assumptions. -/
theorem order_unique (G : Graph I) (f : I → ℕ) {x y : I → ℝ}
    (hx : step (ordered G f) x = x) (hy : step (ordered G f) y = y) : x = y := by
  funext i
  induction i using (measure f).wf.induction with
  | h i ih =>
    refine (congrFun hx i).symm.trans (Eq.trans ?_ (congrFun hy i))
    unfold step
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · rw [ih j e]
    · simp [ordered, e]

theorem order_eq_paths (G : Graph I) (f : I → ℕ) {x : I → ℝ}
    (hx : step (ordered G f) x = x) : x = fun i => (paths G f i : ℝ) :=
  order_unique G f hx (paths_fixed G f)

/-- A path ending at i is either a singleton, or an earlier endpoint j,
a choice of one of the q edge labels, and a path ending at j. There are
no extensions along a nonedge, since it offers no label. -/
def Route {V : Type u} (G : Graph V) (f : V → ℕ) (i : V) : Type u :=
  Unit ⊕ Σ j : V, if _h : f j < f i then Fin (G.q i j) × Route G f j else ULift.{u} Empty
termination_by f i

theorem route_count (G : Graph I) (f : I → ℕ) (i : I) :
    Finite (Route G f i) ∧ ∀ [Fintype (Route G f i)], Fintype.card (Route G f i) = paths G f i := by
  induction i using (measure f).wf.induction with
  | h i ih =>
    let T := fun j : I => if f j < f i then Fin (G.q i j) × Route G f j else ULift.{u} Empty
    haveI ht (j : I) : Finite (T j) := by
      unfold T
      split
      · rename_i e
        haveI := (ih j e).1
        infer_instance
      · infer_instance
    have he : Route G f i = (Unit ⊕ Σ j, T j) := by
      rw [Route]
      simp only [T, dite_eq_ite]
    rw [he]
    classical
    letI ti (j) : Fintype (T j) := Fintype.ofFinite _
    letI canonical : Fintype (Unit ⊕ Σ j, T j) := inferInstance
    refine ⟨inferInstance, ?_⟩
    intro inst
    rw [Subsingleton.elim inst canonical]
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit, paths]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · haveI : Finite (Route G f j) := (ih j e).1
      letI := Fintype.ofFinite (Route G f j)
      rw [dite_eq_left e]
      have eq : T j = (Fin (G.q i j) × Route G f j) := ite_eq_left e
      exact (Fintype.card_congr (Equiv.cast eq)).trans (by simp [(ih j e).2])
    · rw [dite_eq_right e]
      have eq : T j = ULift.{u} Empty := ite_eq_right e
      exact (Fintype.card_congr (Equiv.cast eq)).trans (by simp)

theorem total_paths (G : Graph I) (f : I → ℕ) :
    ∃ ft : Fintype (Σ i, Route G f i), @Fintype.card _ ft = ∑ i, paths G f i := by
  classical
  haveI hf (i : I) : Finite (Route G f i) := (route_count G f i).1
  letI tf (i : I) : Fintype (Route G f i) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun i _ => (route_count G f i).2

#print axioms route_count
#print axioms total_paths
#print axioms order_form
#print axioms paths_fixed
#print axioms order_feasible
#print axioms order_unique
#print axioms order_eq_paths
end Replication.GraphMargin
end

/- From GraphSort.lean -/
/-!
# Extracting a vertex order from a pure graph form

An interaction with zero reverse loss has forward loss exactly q.
Every edge therefore increases the positive fixed point strictly.
Ranking its entries with arbitrary tie breaking recovers the orientation.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem Pattern.zero_reverse {q : ℕ} {l : ℝ} (h : Pattern q l 0) : l = q := by
  obtain ⟨s,hl,hk⟩ := h
  have hc : s.c = 0 := by simpa using hk.symm
  have ⟨ha,hd⟩ : s.a = 1 ∧ s.d = 1 := by simpa [hc] using s.det
  have left := s.left
  have outside := s.outside
  simp only [budget, one_mul, ha, hc, hd] at left outside
  have hb : s.b = q := by omega
  simpa [ha,hb] using hl

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x : I → ℝ}

/-- Break ties in a finite sequence while preserving every strict comparison. -/
private theorem rank_entries (x : I → ℝ) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i j, x i < x j → f i < f j := by
  let e := Fintype.equivFin I
  let S := fun i => univ.filter fun j => x j < x i
  let f := fun i => (S i).card * Fintype.card I + (e i).val
  have ordered_lt (i j : I) (h : x i < x j) : f i < f j := by
    have sub : S i ⊆ S j := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 h⟩
    have small : (S i).card < (S j).card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset sub).mpr
        ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,fun hi => lt_irrefl _ (mem_filter.mp hi).2⟩
    have cmp := Nat.mul_le_mul_right (Fintype.card I) small
    rw [Nat.succ_mul] at cmp
    unfold f
    have lim := (e i).isLt
    omega
  refine ⟨f,?_,ordered_lt⟩
  intro i j he
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · exact ((ordered_lt i j h).ne he).elim
  · have same : S i = S j := by simp only [S, h]
    unfold f at he
    rw [same] at he
    exact e.injective (Fin.ext (Nat.add_left_cancel he))
  · exact ((ordered_lt j i h).ne he.symm).elim

/-- In a pure feasible form each nonzero incoming loss comes from a
strictly earlier vertex in the order of the fixed point. -/
theorem sort_pure (h : Form G L) (hx : 0 ≤ x) (he : step L x = x)
    (hp : ∀ i j, ¬ Mixed L i j) :
    ∃ f : I → ℕ, Function.Injective f ∧ L = ordered G f := by
  obtain ⟨f,hf,rank⟩ := rank_entries x
  have back (i j : I) (hij : f i ≤ f j) : L i j = 0 := by
    refine le_antisymm (le_of_not_gt fun hl => ?_) (h.2 i j).cell.nn
    have z : L j i = 0 :=
      le_antisymm (le_of_not_gt fun hk => hp i j ⟨hl,hk⟩) (h.2 j i).cell.nn
    have eq := Pattern.zero_reverse (z ▸ h.2 i j)
    have natpos : 0 < G.q i j := by rw [eq] at hl; exact_mod_cast hl
    have one : 1 ≤ L i j := by rw [eq]; exact_mod_cast (show 1 ≤ G.q i j from natpos)
    have single := single_le_sum (s := univ) (f := fun k => L i k * x k)
      (fun k _ => mul_nonneg (h.2 i k).cell.nn (hx k)) (mem_univ j)
    apply hij.not_gt
    apply rank
    have row := congrFun he i
    unfold step at row
    linarith [le_mul_of_one_le_left (hx j) one]
  refine ⟨f,hf,?_⟩
  funext i j
  unfold ordered
  split
  · rename_i e
    exact Pattern.zero_reverse (back j i e.le ▸ h.2 i j)
  · rename_i e
    exact back i j (le_of_not_gt e)

#print axioms Pattern.zero_reverse
#print axioms sort_pure
end Replication.GraphMargin
end

/- From GraphSupport.lean -/
/-!
# Sparsity for graph margins

Choose a smallest set of columns which achieves all row bounds at no
greater cost. A linear relation on it permits a cost-nonincreasing
perturbation up to the first zero coefficient. Thus the columns are
independent. If every column wins on at most one row, each row must
receive exactly one of the remaining columns.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
private theorem direction (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) :
    ∃ d : J → ℝ, (∀ i, ∑ j ∈ s, g i j * d j = 0) ∧
      0 ≤ ∑ j ∈ s, d j ∧ ∃ j ∈ s, 0 < d j := by
  obtain ⟨d, hzero, j, hj, hdj⟩ := not_linearIndepOn_finset_iff.mp h
  have hrow (i : I) : ∑ k ∈ s, g i k * d k = 0 := by
    simpa! only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_comm]
      using congrFun hzero i
  by_cases hd : 0 ≤ ∑ k ∈ s, d k
  · refine ⟨d, hrow, hd, ?_⟩
    by_contra! hbad
    exact hdj ((sum_eq_zero_iff_of_nonpos hbad).mp ((sum_nonpos hbad).antisymm hd) j hj)
  · refine ⟨fun k => -d k, fun i => ?_, ?_, ?_⟩
    · simp only [mul_neg, sum_neg_distrib, hrow, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonneg.mpr (le_of_not_ge hd)
    · by_contra! hbad
      exact hd (sum_nonneg fun k hk => neg_nonpos.mp (hbad k hk))

omit [Fintype I] [Fintype J] in
private theorem eliminate [DecidableEq J] (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) (v : J → ℝ)
    (hv : ∀ j ∈ s, 0 ≤ v j) :
    ∃ j ∈ s, ∃ w : J → ℝ, (∀ k ∈ s.erase j, 0 ≤ w k) ∧
      (∑ k ∈ s.erase j, w k) ≤ ∑ k ∈ s, v k ∧
      ∀ i, ∑ k ∈ s.erase j, g i k * w k = ∑ k ∈ s, g i k * v k := by
  obtain ⟨d, hrow, hcost, k, hk, hdk⟩ := direction g s h
  obtain ⟨j, hj, hm⟩ := exists_min_image (s.filter fun k => 0 < d k)
    (fun k => v k / d k) ⟨k, mem_filter.mpr ⟨hk,hdk⟩⟩
  obtain ⟨hjs, hdj⟩ := mem_filter.mp hj
  let t := v j / d j
  have ht : 0 ≤ t := div_nonneg (hv j hjs) hdj.le
  let w := fun k => v k - t * d k
  have hw : w j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hdj.ne').symm
  refine ⟨j, hjs, w, ?_, ?_, ?_⟩
  · intro a ha
    have has := (mem_erase.mp ha).2
    apply sub_nonneg.mpr
    by_cases hda : 0 < d a
    · exact (le_div_iff₀ hda).mp (hm a (mem_filter.mpr ⟨has,hda⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hda)).trans (hv a has)
  · rw [sum_erase s hw]
    simp only [w, sum_sub_distrib, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ht hcost)
  · intro i
    rw [sum_erase s (a := j) (f := fun k => g i k * w k) (by simp only [hw, mul_zero])]
    calc
      _ = ∑ k ∈ s, (g i k * v k - t * (g i k * d k)) := by
        apply sum_congr rfl
        intro a _
        unfold w
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hrow, mul_zero, sub_zero]

/-- All totals can be preserved with at most as many columns as rows,
without increasing the sum of weights. This part allows arbitrary signs. -/
theorem sparse (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u) :
    ∃ (s : Finset J) (v : J → ℝ), s.card ≤ Fintype.card I ∧
      (∀ j ∈ s, 0 ≤ v j) ∧ (∑ j ∈ s, v j) ≤ ∑ j, u j ∧
      ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j := by
  classical
  let P := fun s : Finset J => ∃ v : J → ℝ, (∀ j ∈ s, 0 ≤ v j) ∧
    (∑ j ∈ s, v j) ≤ ∑ j, u j ∧ ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j
  have all : P univ := ⟨u, fun j _ => hu j, le_rfl, fun _ => rfl⟩
  obtain ⟨s, hs, hm⟩ := exists_min_image (univ.powerset.filter P) Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), all⟩⟩
  obtain ⟨v, hv, hc, hr⟩ := (mem_filter.mp hs).2
  refine ⟨s,v,?_,hv,hc,hr⟩
  have hind : LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J) := by
    by_contra h
    obtain ⟨j, hj, w, hw, hwc, hwr⟩ := eliminate g s h v hv
    have hs' : P (s.erase j) :=
      ⟨w, hw, hwc.trans hc, fun i => (hwr i).trans (hr i)⟩
    exact (card_erase_lt_of_mem hj).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hs'⟩))
  have basis : LinearIndependent ℝ (fun (j : s) i => g i j.val) := hind
  simpa only [Fintype.card_coe, Module.finrank_pi] using basis.fintype_card_le_finrank

/-- With one possible winner per column and positive totals, compression
gives exactly one distinct winning column for each row. -/
theorem compress (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u)
    (hw : ∀ i, 1 ≤ ∑ j, g i j * u j)
    (hs : ∀ i k j, 0 < g i j → 0 < g k j → i = k) :
    ∃ (f : I → J) (x : I → ℝ), Function.Injective f ∧ (∀ i, 0 < g i (f i)) ∧
      0 ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j ∧ ∀ i, 1 ≤ ∑ k, g i (f k) * x k := by
  classical
  obtain ⟨s, v, hcard, hv, hc, hr⟩ := sparse g u hu
  have winner (i : I) : ∃ j ∈ s, 0 < g i j := by
    by_contra! h
    have hn : ∑ j ∈ s, g i j * v j ≤ 0 :=
      sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (h j hj) (hv j hj)
    rw [hr] at hn
    exact not_lt_of_ge hn (zero_lt_one.trans_le (hw i))
  choose f hf hpos using winner
  have hinj : Function.Injective f := by
    intro i k h
    exact hs i k (f k) (h ▸ hpos i) (hpos k)
  have heq : univ.image f = s := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hf i
    · rw [card_image_of_injective _ hinj, card_univ]
      exact hcard
  refine ⟨f, fun i => v (f i), hinj, hpos, fun i => hv _ (hf i), ?_, ?_⟩
  · rw [← heq, sum_image hinj.injOn] at hc
    exact hc
  · intro i
    have e := hr i
    rw [← heq, sum_image hinj.injOn] at e
    exact (hw i).trans e.ge

#print axioms sparse
#print axioms compress
end Replication.GraphMargin
end

/- From GraphTables.lean -/
/-!
# Reduction from arbitrary score tables to one probe per vertex

Positive single gains are bounded by one. There is no lower bound on
negative gains. A graph specifies an individual forbidden length per pair.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- All words through the specified length, including repeated probes. -/
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

/-- Every positive margin, scaled to unit totals, admits a bounded graph form. -/
theorem reduce_table (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (u : J → ℝ) (hu : 0 ≤ u) (hw : ∀ i, 1 ≤ ∑ j, g i j * u j) :
    ∃ L x, Form G L ∧ 0 ≤ x ∧ step L x ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j := by
  classical
  obtain ⟨f,x,_,hf,hx,hc,hr⟩ := compress g u hu hw hg.single
  let U : I → I → ℝ := fun i j => (if i = j then 1 else 0) - g i (f j) / g i (f i)
  have hn (i j : I) : 0 ≤ U i j := by
    by_cases e : i = j
    · subst j
      simp [U, (hf i).ne']
    · have z : g i (f j) ≤ 0 := le_of_not_gt fun h => e (hg.single _ _ _ h (hf j))
      simpa [U,e] using neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg z (hf i).le)
  have hs : step U x ≤ x := by
    intro i
    have z : 1 ≤ (∑ j, g i (f j) * x j) / g i (f i) :=
      (one_le_div (hf i)).mpr ((hg.cap i _).trans (hr i))
    have e : ∑ j, U i j * x j = x i - (∑ j, g i (f j) * x j) / g i (f i) := by
      simp [U,sub_mul,ite_mul,sum_sub_distrib,div_mul_eq_mul_div]
      simp only [div_eq_mul_inv, sum_mul]
    unfold step
    rw [e]
    linarith
  have aux (i k : I) (e : i ≠ k) (m n : ℕ)
      (h : g i (f i) * m + g i (f k) * n ≤ 0) : (m:ℝ) ≤ U i k * n := by
    simp only [U, ite_eq_right e, zero_sub, neg_mul, div_mul_eq_mul_div, ← neg_div]
    apply (le_div_iff₀ (hf i)).mpr
    linarith
  have hb (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let w := fun j => (if j = f i then m else 0) + (if j = f k then n else 0)
    have z := hg.block i k e w (by simpa [w,sum_add_distrib] using hm)
    simp [w,mul_add,mul_ite,sum_add_distrib] at z
    exact z.imp (aux i k e m n) (fun h => aux k i e.symm n m (by rwa [add_comm]))
  obtain ⟨L,hL,h⟩ := refine_table G U x hn hs hx hb
  exact ⟨L,x,hL,hx,h,hc⟩

variable [DecidableEq I]

def gains (L : I → I → ℝ) (i j : I) : ℝ := (if i = j then 1 else 0) - L i j

theorem gains_sum (L : I → I → ℝ) (x : I → ℝ) (i : I) :
    ∑ j, gains L i j * x j = x i - ∑ j, L i j * x j := by
  simp [gains,sub_mul,ite_mul,sum_sub_distrib]

theorem legal_gains {G : Graph I} {L : I → I → ℝ} (h : Form G L) :
    Legal G (gains L) := by
  have hn (i j) := (h.2 i j).cell.nn
  have only (i j) (e : 0 < gains L i j) : i = j := by
    by_contra z
    simp only [gains, ite_eq_right z] at e
    linarith [hn i j]
  refine ⟨fun i j => ?_, fun i k j a b => (only i j a).trans (only k j b).symm, ?_⟩
  · unfold gains
    split <;> linarith [hn i j]
  intro i k e w hw
  have z := sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ ({i,k} : Finset I)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair e] at z
  have neg (u v : I) (ht : (w u:ℝ) ≤ L u v * w v) :
      (∑ j, gains L u j * (w j:ℝ)) ≤ 0 := by
    rw [gains_sum]
    exact sub_nonpos.mpr (ht.trans (single_le_sum (f := fun j => L u j * (w j:ℝ))
      (fun j _ => mul_nonneg (hn u j) (Nat.cast_nonneg _)) (mem_univ v)))
  exact ((h.2 i k).blocks _ _ (z.trans hw)).imp (neg i k) (neg k i)

#print axioms reduce_table
#print axioms legal_gains
#print axioms gains_sum
end Replication.GraphMargin
end

/- From GraphOptimum.lean -/
/-!
# The optimal margin from path counts

The normalization hypothesis in this module isolates the graph argument
from the optimization over arbitrary finite probe sets. The ordering,
its legal score table, its integer word and its probability distribution
are chosen before the competing experiment.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

universe u v
variable {I : Type u} [Fintype I]

private theorem div_total {J : Type*} [Fintype J] (a : J → ℝ) (c : ℝ) :
    (∑ j, a j) / c = ∑ j, a j / c := by
  simp only [div_eq_mul_inv, sum_mul]

def Cheapest (G : Graph I) (f : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ t : I → ℕ, Function.Injective t →
    ∑ i, paths G f i ≤ ∑ i, paths G t i

/-- Natural path counts admit a minimum even with unbounded rank labels. -/
theorem exists_cheapest (G : Graph I) : ∃ f, Cheapest G f := by
  let P := fun n : ℕ => ∃ f : I → ℕ, Function.Injective f ∧ ∑ i, paths G f i = n
  have hex : ∃ n, P n := by
    let e := Fintype.equivFin I
    exact ⟨_,fun i => (e i).val,fun _ _ h => e.injective (Fin.ext h),rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec hex
  refine ⟨f,hf,fun t ht => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨t,ht,rfl⟩

/-- Every ordered gain table gives exactly one net unit on each row. -/
theorem unit_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1 := by
  rw [gains_sum (ordered G f) (fun j => (paths G f j : ℝ))]
  have he := congrFun (paths_fixed G f) i
  unfold step at he
  linarith

/-- The same word is componentwise least among all strict wins on this table. -/
theorem least_word (G : Graph I) (f : I → ℕ) (w : I → ℕ)
    (hw : ∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) :
    ∀ i, paths G f i ≤ w i := by
  intro i
  induction i using (measure f).wf.induction with
  | h i ih =>
    have hrow := hw i
    rw [gains_sum (ordered G f) (fun j => (w j : ℝ)), sub_pos] at hrow
    have hlt : (∑ j, if f j < f i then G.q i j * w j else 0) < w i := by
      simp only [ordered, ite_mul, zero_mul] at hrow
      exact_mod_cast hrow
    rw [paths, add_comm]
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (sum_le_sum ?_) hlt
    intro j _
    by_cases e : f j < f i
    · rw [dite_eq_left e, ite_eq_left e]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

def weight (G : Graph I) (f : I → ℕ) : ℝ := ∑ i, (paths G f i : ℝ)

def frequency (G : Graph I) (f : I → ℕ) (i : I) : ℝ :=
  (paths G f i : ℝ) / weight G f

theorem weight_pos [Nonempty I] (G : Graph I) (f : I → ℕ) : 0 < weight G f := by
  apply sum_pos _ univ_nonempty
  intro i _
  have hi : 0 < paths G f i := by rw [paths]; omega
  exact_mod_cast hi

theorem probability [Nonempty I] (G : Graph I) (f : I → ℕ) :
    frequency G f ∈ stdSimplex ℝ I := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (weight_pos G f).le, ?_⟩
  simp only [frequency, ← div_total]
  exact div_self (weight_pos G f).ne'

theorem normalized_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f := by
  simp only [frequency, ← mul_div_assoc, ← div_total, unit_totals]

/-- A single order certifies the optimum against all finite legal tables.
The shortest-word conclusion concerns only the indicated attaining table. -/
structure Optimal (G : Graph I) (f : I → ℕ) : Prop where
  cheapest : Cheapest G f
  positive : 0 < weight G f
  legal : Legal G (gains (ordered G f))
  word : ∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1
  least : ∀ w : I → ℕ, (∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) →
    ∀ i, paths G f i ≤ w i
  simplex : frequency G f ∈ stdSimplex ℝ I
  attains : ∀ i, ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f
  upper : ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
    ∀ p ∈ stdSimplex ℝ J, ∀ δ : ℝ, (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / weight G f

/-- Convert the graph reduction into an attained upper bound on every
continuous margin, with no a priori bound on the number of probes. -/
theorem optimum [Nonempty I] (G : Graph I)
    (normal : ∀ (L : I → I → ℝ) (x : I → ℝ), Form G L → 0 ≤ x → step L x ≤ x →
      ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i) :
    ∃ f, Optimal.{u,v} G f := by
  obtain ⟨f,hf⟩ := exists_cheapest G
  refine ⟨f,hf,weight_pos G f,legal_gains (order_form G f hf.1),
    unit_totals G f, least_word G f, probability G f, normalized_totals G f, ?_⟩
  intro J _ g hg p hp δ hw
  rcases le_or_gt δ 0 with h|h
  · exact h.trans (div_nonneg zero_le_one (weight_pos G f).le)
  let u := fun j => p j / δ
  have hu : 0 ≤ u := fun j => div_nonneg (hp.1 j) h.le
  have hw' (i : I) : 1 ≤ ∑ j, g i j * u j := by
    simp only [u, ← mul_div_assoc, ← div_total]
    exact (one_le_div h).mpr (hw i)
  obtain ⟨L,x,hL,hx,hs,hcost⟩ := reduce_table G g hg u hu hw'
  obtain ⟨t,ht,hbound⟩ := normal L x hL hx hs
  have cheap : weight G f ≤ weight G t := by
    unfold weight
    exact_mod_cast hf.2 t ht
  have total : ∑ j, u j = 1 / δ := by simp only [u, ← div_total, hp.2]
  have bound := cheap.trans (hbound.trans (hcost.trans_eq total))
  apply (le_div_iff₀ (weight_pos G f)).mpr
  rw [mul_comm]
  exact (le_div_iff₀ h).mp bound

#print axioms exists_cheapest
#print axioms unit_totals
#print axioms least_word
#print axioms probability
#print axioms normalized_totals
#print axioms optimum
end Replication.GraphMargin
end

/- From DelayPositions.lean -/
/-!
# Expanding a word into positions

Retain the entire legal table on the copies. In particular the block
condition still tests arbitrary repetitions of a single position.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem positions {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    Legal G (fun i (a : Σ j, Fin (w j)) => g i a.1) ∧
    (∀ i, 0 < ∑ a : (Σ j, Fin (w j)), g i a.1) ∧
    Fintype.card (Σ j, Fin (w j)) = ∑ j, w j := by
  refine ⟨⟨fun i a => hg.cap i a.1, fun i k a => hg.single i k a.1, ?_⟩, ?_, ?_⟩
  · intro i k e p hp
    rw [Fintype.sum_sigma] at hp
    simpa only [Fintype.sum_sigma,Nat.cast_sum,mul_sum] using
      hg.block i k e (fun j => ∑ a : Fin (w j), p ⟨j,a⟩) hp
  · intro i
    simpa [Fintype.sum_sigma,mul_comm] using hw i
  · simp [Fintype.card_sigma]

#print axioms positions
end Replication.GraphMargin
end

/- From DelayPrefixCap.lean -/
/-!
# Truncating at the last paid position

Remove a largest gain and charge it against the budget. Repeating
this argument produces a positive cap without ordering the positions
or imposing any condition on equal gains.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem prefix_cap {J : Type*} [DecidableEq J] (g : J → ℝ)
    (W : Finset J) (k : ℕ) (D : ℝ) (hk : 0 < k)
    (large : D < ∑ j ∈ W, g j)
    (small : ∀ V ⊆ W, V.card < k → ∑ j ∈ V, g j ≤ D) :
    ∃ c : ℝ, 0 < c ∧ (∃ j ∈ W, g j = c) ∧
      (k:ℝ)-1 < ∑ j ∈ W, min 1 (g j / c) := by
  induction k generalizing W D with
  | zero => omega
  | succ k ih =>
    have hD : 0 ≤ D := by simpa using small ∅ (empty_subset _) (by simp)
    have hw : W.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at large
      exact hD.not_gt large
    obtain ⟨j,hj,mj⟩ := exists_max_image W g hw
    have hp : 0 < g j := by
      by_contra! h
      exact (hD.trans_lt large).not_ge (sum_nonpos fun v hv => (mj v hv).trans h)
    by_cases z : k = 0
    · subst k
      refine ⟨g j,hp,⟨j,hj,rfl⟩,?_⟩
      have eq : (∑ v ∈ W, min 1 (g v / g j)) = (∑ v ∈ W, g v) / g j := by
        simp only [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro v hv
        rw [← div_eq_mul_inv]
        exact min_eq_right ((div_le_one hp).mpr (mj v hv))
      rw [eq]
      simpa using div_pos (hD.trans_lt large) hp
    have l : D - g j < ∑ v ∈ W.erase j, g v := by
      rw [← add_sum_erase _ g hj] at large
      linarith
    have s (V : Finset J) (sub : V ⊆ W.erase j) (card : V.card < k) :
        ∑ v ∈ V, g v ≤ D - g j := by
      have out : j ∉ V := fun h => notMem_erase _ _ (sub h)
      have b := small (insert j V) (insert_subset hj (sub.trans (erase_subset _ _)))
        (by rw [card_insert_of_notMem out]; omega)
      rw [sum_insert out] at b
      linarith
    obtain ⟨c,hc,⟨v,hv,ev⟩,bc⟩ := ih _ _ (Nat.pos_of_ne_zero z) l s
    have hv' := (mem_erase.mp hv).2
    refine ⟨c,hc,⟨v,hv',ev⟩,?_⟩
    have hle : c ≤ g j := ev ▸ mj v hv'
    rw [← add_sum_erase _ _ hj,min_eq_left ((one_le_div hc).mpr hle)]
    push_cast
    linarith

#print axioms prefix_cap
end Replication.GraphMargin
end

/- From DelayRace.lean -/
/-!
# Integer delay from a two-row selection argument

Choose a largest subset with both scores at most one and with at most
`m` positions from the first row and `n` from the second. A nonpositive
score forces the corresponding position limit to be attained, since one
more position of that row could otherwise be added. Deleting the subset
preserves the strict threshold for that row and costs at most one unit of
the other threshold. This gives a descent on the sum of thresholds.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

namespace DelayRace
variable {ι : Type*} [DecidableEq ι]
variable {I J S : Finset ι} {x y : ι → ℝ} {A B m n : ℕ}

private def Fits (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) (S : Finset ι) : Prop :=
  S ⊆ I ∪ J ∧ (I ∩ S).card ≤ m ∧ (J ∩ S).card ≤ n ∧
    (∑ i ∈ S, x i) ≤ 1 ∧ (∑ i ∈ S, y i) ≤ 1

private theorem Fits.swap (h : Fits I J x y m n S) : Fits J I y x n m S :=
  ⟨by rw [union_comm]; exact h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

private theorem largest (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) :
    ∃ S, Fits I J x y m n S ∧ ∀ T, Fits I J x y m n T → T.card ≤ S.card := by
  classical
  let F := (I ∪ J).powerset.filter (Fits I J x y m n)
  have h : F.Nonempty := ⟨∅, by simp [F, Fits]⟩
  obtain ⟨S,hS,maxS⟩ := exists_max_image F card h
  exact ⟨S,(mem_filter.mp hS).2,fun T hT =>
    maxS T (mem_filter.mpr ⟨mem_powerset.mpr hT.1,hT⟩)⟩

private theorem leftover (hd : Disjoint I J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0) (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i)
    (hs : S ⊆ I ∪ J) (hz : (∑ i ∈ S, x i) ≤ 0) : A ≤ (I \ S).card := by
  have eq := sum_sdiff (f := x) hs
  rw [union_sdiff_distrib, sum_union (hd.mono sdiff_subset sdiff_subset)] at eq
  have lo : (∑ i ∈ J \ S, x i) ≤ 0 :=
    sum_nonpos fun i hi => (hj i (mem_sdiff.mp hi).1).2
  have up : (∑ i ∈ I \ S, x i) ≤ ((I \ S).card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ I \ S, (1:ℝ) := sum_le_sum fun i h => (hi i (mem_sdiff.mp h).1).1
      _ = _ := by simp
  have lt : (A:ℝ) < ((I \ S).card:ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

private theorem saturated (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hI : I.card < A + m*B)
    (hs : Fits I J x y m n S) (maxS : ∀ T, Fits I J x y m n T → T.card ≤ S.card)
    (hz : (∑ i ∈ S, x i) ≤ 0) :
    0 < B-1 ∧ (I \ S).card < A + m*(B-1) ∧ (I ∩ S).card = m := by
  obtain ⟨sub,ci,cj,_,sy⟩ := hs
  have low := leftover hd hi hj hx sub hz
  have full : (I ∩ S).card = m := by
    by_contra ne
    obtain ⟨i,hi'⟩ := card_pos.mp (hA.trans_le low)
    obtain ⟨hI',hS'⟩ := mem_sdiff.mp hi'
    have hJ' := disjoint_left.mp hd hI'
    obtain ⟨cap,neg⟩ := hi i hI'
    have add : Fits I J x y m n (insert i S) := by
      refine ⟨insert_subset (mem_union_left _ hI') sub, ?_, ?_, ?_, ?_⟩
      · rw [inter_insert_of_mem hI', card_insert_of_notMem (by simp [hS'])]
        omega
      · rwa [inter_insert_of_notMem hJ']
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_right hz).trans cap
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_left neg).trans sy
    have bad := maxS _ add
    rw [card_insert_of_notMem hS'] at bad
    omega
  have size := card_sdiff_add_card_inter I S
  have mul : m*B = m*(B-1) + m := by
    rw [← Nat.mul_succ, show (B-1).succ = B by omega]
  have shrink : (I \ S).card < A + m*(B-1) := by omega
  refine ⟨?_,shrink,full⟩
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e, mul_zero, add_zero] at shrink
  exact shrink.not_ge low

private theorem used (hs : S ⊆ I ∪ J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hn : 0 < n) (sat : (∑ i ∈ S, y i) ≤ 0 → (J ∩ S).card = n) :
    (J \ S).card < J.card := by
  have size := card_sdiff_add_card_inter J S
  by_contra! e
  have z : (J ∩ S).card = 0 := by omega
  have low : (∑ i ∈ S, y i) ≤ 0 := by
    apply sum_nonpos
    intro i h
    rcases mem_union.mp (hs h) with h'|h'
    · exact (hi i h').2
    · exact ((card_pos.mpr ⟨i,mem_inter.mpr ⟨h',h⟩⟩).ne' z).elim
  exact hn.ne (z.symm.trans (sat low))

private theorem descent (fuel : ℕ) (h : A+B ≤ fuel) (hA : 0 < A) (hB : 0 < B)
    (hm : 0 < m) (hn : 0 < n) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (hI : I.card < A + m*B) (hJ : J.card < B + n*A)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ m+n → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    False := by
  induction fuel generalizing I J A B with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨S,hs,maxS⟩ := largest I J x y m n
    have satX := saturated hA hB hd hi hj hx hI hs maxS
    have satY := saturated hB hA hd.symm hj hi (by rwa [union_comm]) hJ hs.swap
      (fun T h => maxS T h.swap)
    obtain ⟨sub,ci,cj,sx,sy⟩ := hs
    have size : S.card ≤ m+n := by
      have eq : S = (I ∩ S) ∪ (J ∩ S) := by
        ext i
        simp only [mem_union,mem_inter]
        exact ⟨fun h => (mem_union.mp (sub h)).imp (fun a => ⟨a,h⟩) (fun a => ⟨a,h⟩),
          fun h => h.elim And.right And.right⟩
      exact (congrArg card eq).le.trans ((card_union_le _ _).trans (Nat.add_le_add ci cj))
    have eqX := sum_sdiff (f := x) sub
    have eqY := sum_sdiff (f := y) sub
    rw [union_sdiff_distrib] at eqX eqY
    have hd' : Disjoint (I \ S) (J \ S) := hd.mono sdiff_subset sdiff_subset
    have hi' : ∀ i ∈ I \ S, x i ≤ 1 ∧ y i ≤ 0 := fun i h => hi i (mem_sdiff.mp h).1
    have hj' : ∀ j ∈ J \ S, y j ≤ 1 ∧ x j ≤ 0 := fun j h => hj j (mem_sdiff.mp h).1
    have block' (T : Finset ι) (ht : T ⊆ (I \ S) ∪ (J \ S)) :=
      block T (ht.trans (union_subset_union sdiff_subset sdiff_subset))
    rcases block S sub size with hz|hz
    · obtain ⟨pos,shrink,_⟩ := satX hz
      have other := used sub hi hn (fun e => (satY e).2.2)
      refine ih (A := A) (B := B-1) (by omega) hA pos hd' hi' hj' ?_ ?_ shrink
        (by omega) block'
      · linarith
      · rw [Nat.cast_sub hB, Nat.cast_one]
        linarith
    · obtain ⟨pos,shrink,_⟩ := satY hz
      have other := used (I := J) (J := I) (S := S) (by rwa [union_comm]) hj hm
        (fun e => (satX e).2.2)
      refine ih (A := A-1) (B := B) (by omega) pos hB hd' hi' hj' ?_ ?_ (by omega)
        shrink block'
      · rw [Nat.cast_sub hA, Nat.cast_one]
        linarith
      · linarith

end DelayRace

/-- An integer obstruction for two disjoint sets of positions. The two
quotients use opposite thresholds and are rounded down separately. -/
theorem delay_race {ι : Type*} [DecidableEq ι] (I J : Finset ι) (x y : ι → ℝ)
    (A B q : ℕ) (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ q+1 → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    q ≤ (I.card-A)/B + (J.card-B)/A := by
  by_contra! bad
  let m := (I.card-A)/B + 1
  let n := (J.card-B)/A + 1
  have hI : I.card-A < m*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have hJ : J.card-B < n*A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  exact DelayRace.descent (A+B) le_rfl hA hB (m := m) (n := n)
    (Nat.succ_pos _) (Nat.succ_pos _) hd hi hj hx hy (by omega) (by omega)
    (fun S hs h => block S hs (by unfold m n at h; omega))

#print axioms delay_race
end Replication.GraphMargin
end

/- From DelayPrefix.lean -/
/-!
# Response lengths against sets of opponents

For each set of opponents, choose as few positions as possible to beat
the losses from all their positive positions. For an added opponent,
the two resulting choices together still beat the previous losses on
both rows. Capping and rescaling turns those losses into integer
thresholds for the two-row selection argument.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem prefix_nonpos {J : Type*} (g : J → ℝ) (c : ℝ) (hc : 0 < c)
    (V : Finset J) (h : (∑ w ∈ V, g w) ≤ 0) :
    (∑ w ∈ V, min 1 (g w / c)) ≤ 0 := by
  calc
    _ ≤ ∑ w ∈ V, g w / c := sum_le_sum fun _ _ => min_le_right _ _
    _ = (∑ w ∈ V, g w) / c := by simp only [div_eq_mul_inv,sum_mul]
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hc.le

variable {I J : Type*} [Fintype J]

theorem prefix_block (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (i k : I) (e : i ≠ k) (V : Finset J) (h : V.card ≤ G.q i k + 1) :
    (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0 := by
  classical
  let v := fun w => if w ∈ V then 1 else (0:ℕ)
  have he : univ.filter (fun w => w ∈ V) = V := by ext; simp
  have hc : (∑ w, v w) = V.card := by
    unfold v
    rw [← sum_filter,he]
    simp
  have ht (r : I) : (∑ w, g r w * (v w:ℝ)) = ∑ w ∈ V, g r w := by
    simp only [v,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,he]
  simpa only [ht] using hg.block i k e v (hc.trans_le h)

variable [Fintype I] [DecidableEq I]

theorem prefix_rows (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ, (∀ i S, 0 < F i S) ∧ (∀ i, F i ∅ = 1) ∧
      (∀ i, Monotone (F i)) ∧ (∑ i, F i univ) ≤ Fintype.card J ∧
      (∑ i, (univ.filter fun w => 0 < g i w).card) ≤ Fintype.card J ∧
      (∀ i, F i univ ≤ (univ.filter fun w => 0 < g i w).card) ∧
      ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
        G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S := by
  classical
  let P := fun i => univ.filter fun w => 0 < g i w
  have hp {i w} : w ∈ P i ↔ 0 < g i w := by simp [P]
  have partition : ∑ i, (P i).card ≤ Fintype.card J := by
    simp only [card_eq_sum_ones, P, sum_filter]
    rw [sum_comm, ← card_univ, card_eq_sum_ones]
    apply sum_le_sum
    intro w _
    by_cases h : ∃ i, 0 < g i w
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i, ite_eq_left hi]
      · intro k _ hk
        exact ite_eq_right fun h => hk (hg.single _ _ _ h hi)
      · simp
    · push Not at h
      simp [not_lt.mpr (h _)]
  let loss := fun i k => if i = k then 0 else -(∑ w ∈ P k, g i w)
  have neg {i k : I} (e : i ≠ k) {w : J} (h : w ∈ P k) : g i w ≤ 0 :=
    le_of_not_gt fun u => e (hg.single _ _ _ u (hp.mp h))
  have nn (i k) : 0 ≤ loss i k := by
    unfold loss
    split
    · exact le_rfl
    · rename_i e
      exact neg_nonneg.mpr (sum_nonpos fun _ hw => neg e hw)
  have more (i) : (∑ k, loss i k) < ∑ w ∈ P i, g i w := by
    have h : (∑ w, g i w) ≤ ∑ k, ∑ w ∈ P k, g i w := by
      simp only [P,sum_filter]
      rw [sum_comm (s := (univ : Finset I))]
      apply sum_le_sum
      intro w _
      by_cases h : ∃ k, 0 < g k w
      · obtain ⟨k,hk⟩ := h
        rw [sum_eq_single k, ite_eq_left hk]
        · intro j _ hj
          exact ite_eq_right fun t => hj (hg.single _ _ _ t hk)
        · simp
      · push Not at h
        simpa [not_lt.mpr (h _)] using h i
    rw [← add_sum_erase univ (fun k => loss i k) (mem_univ i)]
    rw [← add_sum_erase univ (fun k => ∑ w ∈ P k, g i w) (mem_univ i)] at h
    have z : ∑ k ∈ univ.erase i, loss i k = -(∑ k ∈ univ.erase i, ∑ w ∈ P k, g i w) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1.symm
    rw [z,show loss i i = 0 by simp [loss]]
    linarith [hw i]
  let D := fun i (S : Finset I) => ∑ k ∈ S, loss i k
  have mono (i) : Monotone (D i) :=
    fun _ _ h => sum_le_sum_of_subset_of_nonneg h fun k _ _ => nn i k
  have pick (i : I) (S : Finset I) : ∃ u : Finset J, u ⊆ P i ∧ D i S < ∑ w ∈ u, g i w ∧
      ∀ v ⊆ P i, v.card < u.card → ∑ w ∈ v, g i w ≤ D i S := by
    let s := (P i).powerset.filter fun v => D i S < ∑ w ∈ v, g i w
    have h : P i ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      (mono i (subset_univ S)).trans_lt (more i)⟩
    obtain ⟨u,hu,mi⟩ := exists_min_image s Finset.card ⟨_,h⟩
    refine ⟨u,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
    intro v hv lt
    exact le_of_not_gt fun z => lt.not_ge (mi v (mem_filter.mpr ⟨mem_powerset.mpr hv,z⟩))
  choose U sub large small using pick
  have pos (i S) : 0 < (U i S).card := by
    have z : 0 < ∑ w ∈ U i S, g i w :=
      (sum_nonneg fun k _ => nn i k).trans_lt (large i S)
    by_contra! e
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e),sum_empty] at z
    exact lt_irrefl _ z
  refine ⟨fun i S => (U i S).card,pos,?_,?_,?_,partition,fun i => card_le_card (sub i univ),?_⟩
  · intro i
    apply le_antisymm _ (pos i ∅)
    by_contra! lt
    obtain ⟨w,hw⟩ := card_pos.mp (pos i ∅)
    have z := small i ∅ {w} (singleton_subset_iff.mpr (sub i ∅ hw)) (by simpa using lt)
    exact (hp.mp (sub i ∅ hw)).not_ge (by simpa [D] using z)
  · intro i S T h
    exact le_of_not_gt fun lt => ((mono i h).trans_lt (large i T)).not_ge
      (small i S _ (sub i T) lt)
  · exact (sum_le_sum fun i _ => card_le_card (sub i univ)).trans partition
  have any_small (i S) (V : Finset J) (lt : V.card < (U i S).card) : ∑ w ∈ V, g i w ≤ D i S := by
    let R := V.filter fun w => 0 < g i w
    have h : R ⊆ P i := fun w hv => hp.mpr (mem_filter.mp hv).2
    refine le_trans ?_ (small i S R h ((card_filter_le _ _).trans_lt lt))
    unfold R
    rw [sum_filter]
    apply sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact le_of_not_gt (by assumption)
  have disj {i k : I} (e : i ≠ k) (S T) : Disjoint (U i S) (U k T) :=
    disjoint_left.mpr fun w h1 h2 =>
      e (hg.single _ _ w (hp.mp (sub i S h1)) (hp.mp (sub k T h2)))
  have wins {i k : I} (e : i ≠ k) (S T : Finset I) (out : k ∉ S) :
      D i S < ∑ w ∈ U i (insert k S) ∪ U k T, g i w := by
    rw [sum_union (disj e _ _)]
    have n : ∑ w ∈ P k \ U k T, g i w ≤ 0 :=
      sum_nonpos fun _ hw => neg e (mem_sdiff.mp hw).1
    have eq := sum_sdiff (f := g i) (sub k T)
    have a := large i (insert k S)
    unfold D at a ⊢
    rw [sum_insert out,show loss i k = -(∑ w ∈ P k, g i w) from ite_eq_right e] at a
    linarith
  intro i k e S T hs ht
  let X := U i (insert k S)
  let Y := U k (insert i T)
  obtain ⟨c,hc,_,bc⟩ := prefix_cap (g i) (X ∪ Y) _ _ (pos i S)
    (wins e S (insert i T) hs) (fun V _ => any_small i S V)
  obtain ⟨d,hd,_,bd⟩ := prefix_cap (g k) (X ∪ Y) _ _ (pos k T)
    (by rw [union_comm]; exact wins e.symm T (insert k S) ht) (fun V _ => any_small k T V)
  refine delay_race X Y (fun w => min 1 (g i w / c)) (fun w => min 1 (g k w / d))
    _ _ _ (pos i S) (pos k T) (disj e _ _) ?_ ?_ bc bd ?_
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e.symm (sub _ _ h)) hd.le)⟩
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e (sub _ _ h)) hc.le)⟩
  · intro V _ h
    exact (prefix_block G g hg i k e V h).imp
      (prefix_nonpos _ _ hc V) (prefix_nonpos _ _ hd V)

theorem prefix_law (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ, (∀ i S, 0 < F i S) ∧ (∀ i, F i ∅ = 1) ∧
      (∀ i, Monotone (F i)) ∧ (∑ i, F i univ) ≤ Fintype.card J ∧
      ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
        G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S := by
  obtain ⟨F,p,b,m,n,_,_,l⟩ := prefix_rows G g hg hw
  exact ⟨F,p,b,m,n,l⟩

#print axioms prefix_block
#print axioms prefix_rows
#print axioms prefix_law
end Replication.GraphMargin
end
