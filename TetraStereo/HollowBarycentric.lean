module

public import TetraStereo.HollowRestart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The sharp product-sum bound including equality

A normalized barycentric vector b starts with its n largest coordinates.
The omitted last coordinate is 1 minus their sum. At every prefix the
product of the entries divided individually by u is at most the remaining
mass. A logarithmic potential avoids a compactness or minimizer argument.
-/
noncomputable section
namespace Hollow.Bary
open Finset Real

def residual (u n : ℕ) : ℝ := (u : ℝ) / f u n
def part (u n : ℕ) : ℝ := (u : ℝ) / ((f u n : ℝ) + 1)
def tail (b : ℕ → ℝ) (n : ℕ) := 1 - ∑ i ∈ range n, b i
def prod (u : ℕ) (b : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, b i / (u : ℝ)

structure Admissible (u : ℕ) (b : ℕ → ℝ) (n : ℕ) : Prop where
  grid : 0 < u
  pos : ∀ i, i < n → 0 < b i
  ordered : ∀ i, i+1 < n → b (i+1) ≤ b i
  budget : ∀ i, i ≤ n → prod u b i ≤ tail b i

variable {u n : ℕ} {b : ℕ → ℝ}

private theorem fpos (h : 0 < u) (i : ℕ) : 0 < (f u i : ℝ) := by
  induction i with
  | zero => simpa only [f] using Nat.cast_pos.mpr h
  | succ i ih => rw [f,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; positivity

private theorem rpos (h : 0 < u) (i : ℕ) : 0 < residual u i :=
  div_pos (Nat.cast_pos.mpr h) (fpos h i)

private theorem cpos (h : 0 < u) (i : ℕ) : 0 < part u i :=
  div_pos (Nat.cast_pos.mpr h) (by positivity)

private theorem rstep (h : 0 < u) (i : ℕ) :
    residual u (i+1) = residual u i - part u i ∧
    residual u (i+1) = residual u i * (part u i / u) := by
  have hp := fpos h i
  have hu : 0 < (u : ℝ) := by exact_mod_cast h
  unfold residual part
  rw [f,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> field_simp
  ring

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x)/x ∧
    (log y - log x = (y-x)/x → y = x) := by
  rw [← log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  refine ⟨log_le_sub_one_of_pos (div_pos hy hx), fun h => ?_⟩
  by_contra ne
  exact (log_lt_sub_one_of_pos (div_pos hy hx) (mt (div_eq_one_iff_eq hx.ne').mp ne)).ne h

private theorem prod_pos (a : Admissible u b n) (i : ℕ) (hi : i ≤ n) :
    0 < prod u b i := by
  exact Finset.prod_pos fun j h => div_pos (a.pos j (lt_of_lt_of_le (mem_range.mp h) hi))
    (Nat.cast_pos.mpr a.grid)

theorem comparison (a : Admissible u b n) (i : ℕ) (hi : i ≤ n) :
    residual u i ≤ tail b i ∧
    (tail b i = residual u i → ∀ j, j < i → b j = part u j) ∧
    ∀ t : ℝ, 0 < t → (i = 0 ∨ t ≤ b (i-1)) →
      log (residual u i) - log (prod u b i) ≤ (tail b i - residual u i) / t := by
  induction i with
  | zero =>
    have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr a.grid
    simp [residual,f,tail,prod,hu.ne']
  | succ i ih =>
    obtain ⟨_,rigid,pot⟩ := ih (by omega)
    have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr a.grid
    have hx := a.pos i hi
    have hy := cpos a.grid i
    have prior := pot (b i) hx (by
      by_cases z : i = 0
      · exact Or.inl z
      right
      have t := a.ordered (i-1) (by omega)
      rwa [show i-1+1 = i by omega] at t)
    obtain ⟨tan,strict⟩ := tangent hx hy
    have del : tail b (i+1) - residual u (i+1) =
        (tail b i - residual u i) + (part u i - b i) := by
      rw [(rstep a.grid i).1]
      unfold tail
      rw [sum_range_succ]; ring
    have change : log (residual u (i+1)) - log (prod u b (i+1)) =
        log (residual u i) - log (prod u b i) + (log (part u i) - log (b i)) := by
      rw [(rstep a.grid i).2,
        show prod u b (i+1) = prod u b i * (b i / u) by rw [prod,prod,prod_range_succ],
        log_mul (rpos a.grid i).ne' (div_pos hy hu).ne',
        log_mul (prod_pos a i (by omega)).ne' (div_pos hx hu).ne',
        log_div hy.ne' hu.ne',log_div hx.ne' hu.ne']
      ring
    have h : log (residual u (i+1)) - log (prod u b (i+1)) ≤
        (tail b (i+1) - residual u (i+1)) / b i := by
      rw [change,del,add_div]; exact add_le_add prior tan
    have pp := prod_pos a (i+1) hi
    have hh := a.budget (i+1) hi
    have bound : residual u (i+1) ≤ tail b (i+1) := by
      by_contra! lt
      have neg := div_neg_of_neg_of_pos (sub_neg.mpr lt) hx
      have pos := log_lt_log pp (lt_of_le_of_lt hh lt)
      linarith only [pos,neg,h]
    refine ⟨bound,?_,?_⟩
    · intro eq
      have hlog := log_le_log pp (hh.trans eq.le)
      have equal : log (part u i) - log (b i) = (part u i - b i) / b i := by
        have z : (tail b (i+1) - residual u (i+1)) / b i = 0 := by rw [eq,sub_self,zero_div]
        rw [del,add_div] at z
        linarith only [z,prior,tan,change,hlog]
      have pin := (strict equal).symm
      have old : tail b i = residual u i := by
        rw [eq,pin] at del
        linarith only [del]
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with p|rfl
      · exact rigid old j p
      · exact pin
    · intro t ht ht'
      exact h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr bound) ht
        (ht'.resolve_left (by omega)))

theorem sharp (a : Admissible u b n) :
    (u : ℝ) / f u n ≤ 1 - ∑ i ∈ range n, b i ∧
    (1 - ∑ i ∈ range n, b i = (u : ℝ) / f u n →
      ∀ i, i < n → b i = u / ((f u i : ℝ) + 1)) :=
  ⟨(comparison a n le_rfl).1,(comparison a n le_rfl).2.1⟩

/-- Completing the product by the remaining mass is sharp whenever the
omitted entry is no larger than the last retained entry. -/
theorem full_product (a : Admissible u b n)
    (last : n = 0 ∨ tail b n ≤ b (n-1)) :
    residual u n ^ 2 ≤ prod u b n * tail b n ∧
    (residual u n ^ 2 = prod u b n * tail b n →
      tail b n = residual u n ∧ ∀ i < n, b i = part u i) := by
  obtain ⟨low,eq,pot⟩ := comparison a n le_rfl
  have hr := rpos a.grid n
  have ht := hr.trans_le low
  have hp := prod_pos a n le_rfl
  have hpot := pot _ ht last
  obtain ⟨tan,rigid⟩ := tangent ht hr
  have hlog : log (residual u n ^ 2) ≤ log (prod u b n * tail b n) := by
    rw [sq, log_mul hr.ne' hr.ne', log_mul hp.ne' ht.ne']
    rw [sub_div] at hpot tan
    linarith
  refine ⟨(log_le_log_iff (by positivity) (mul_pos hp ht)).mp hlog, fun h => ?_⟩
  have e := congrArg log h
  rw [sq, log_mul hr.ne' hr.ne', log_mul hp.ne' ht.ne'] at e
  have hfix : tail b n = residual u n := by
    symm
    apply rigid
    rw [sub_div] at hpot tan ⊢
    linarith
  exact ⟨hfix,eq hfix⟩

end Hollow.Bary

assert_kernel_only Hollow.Bary.full_product

assert_kernel_only Hollow.Bary.sharp
#print axioms Hollow.Bary.sharp
