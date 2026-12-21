module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import TetraStereo.KernelOnly

@[expose] public section

/-!
# Real phase retrieval from a triangular table of superposed matchings

An injective natural number code for a drawing can use ternary digits
for its edges. Addition then records a double drawing without carries.
Rows are amplitudes with the common sign removed. The hypotheses on the
finite table are separate from the numerical benzo[a]coronene replay.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Phase
open Finset
noncomputable section

variable {T O : Type*} [Fintype T]

def coeff (code : T → ℕ) (f g : T → ℝ) (d : ℕ) : ℝ :=
  ∑ i, ∑ j, if code i + code j = d then f i * g j else 0

/-- The leading term of a product cannot cancel. -/
theorem no_zero_divisors (code : T → ℕ) (inj : Function.Injective code)
    (f g : T → ℝ) (zero : ∀ i j, coeff code f g (code i + code j) = 0) :
    (∀ i, f i = 0) ∨ (∀ j, g j = 0) := by
  classical
  by_contra! h
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h
  obtain ⟨p,hp,top⟩ := (univ.filter fun i => f i ≠ 0).exists_max_image code
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨q,hq,high⟩ := (univ.filter fun j => g j ≠ 0).exists_max_image code
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have lead := zero p q
  unfold coeff at lead
  rw [sum_eq_single p, sum_eq_single q, ite_eq_left rfl] at lead
  · exact mul_ne_zero (mem_filter.mp hp).2 (mem_filter.mp hq).2 lead
  · intro b _ ne
    exact ite_eq_right (fun e => ne (inj (Nat.add_left_cancel e)))
  · simp
  · intro a _ ne
    apply sum_eq_zero
    intro b _
    by_cases na : f a = 0
    · simp [na]
    by_cases nb : g b = 0
    · simp [nb]
    have l := top a (mem_filter.mpr ⟨mem_univ _,na⟩)
    have r := high b (mem_filter.mpr ⟨mem_univ _,nb⟩)
    have u := inj.ne ne
    exact ite_eq_right (by omega)
  · simp

/-- Each double drawing occurs in a row where every other column
present has strictly smaller rank. -/
def Triangular (D : Finset ℕ) (inc : O → ℕ → ℝ) (rank : ℕ → ℕ) : Prop :=
  ∀ d ∈ D, ∃ o, inc o d = 1 ∧ ∀ e ∈ D, e ≠ d → inc o e ≠ 0 → rank e < rank d

theorem eliminate {D : Finset ℕ} {inc : O → ℕ → ℝ} {rank : ℕ → ℕ}
    (tri : Triangular D inc rank) (v : ℕ → ℝ)
    (zero : ∀ o, ∑ d ∈ D, inc o d * v d = 0) : ∀ d ∈ D, v d = 0 := by
  classical
  by_contra! h
  obtain ⟨d,hd,low⟩ := (D.filter fun i => v i ≠ 0).exists_min_image rank
    (by obtain ⟨e,he,u⟩ := h; exact ⟨e,mem_filter.mpr ⟨he,u⟩⟩)
  obtain ⟨mem,ne⟩ := mem_filter.mp hd
  obtain ⟨o,one,lt⟩ := tri d mem
  have row := zero o
  rw [sum_eq_single d, one, one_mul] at row
  · exact ne row
  · intro e he diff
    by_cases h₁ : inc o e = 0
    · rw [h₁,zero_mul]
    by_cases h₂ : v e = 0
    · rw [h₂,mul_zero]
    exact (not_lt_of_ge (low e (mem_filter.mpr ⟨he,h₂⟩)) (lt e he diff h₁)).elim
  · exact fun h => (h mem).elim

theorem recover (code : T → ℕ) (inj : Function.Injective code)
    (D : Finset ℕ) (mem : ∀ i j, code i + code j ∈ D)
    (row : O → T → ℝ) (inc : O → ℕ → ℝ) (rank : ℕ → ℕ)
    (pair : ∀ o i j, row o i * row o j = inc o (code i + code j))
    (tri : Triangular D inc rank) (a b : T → ℝ)
    (same : ∀ o, (∑ i, row o i * a i)^2 = (∑ i, row o i * b i)^2) :
    a = b ∨ a = -b := by
  let f := fun i => a i - b i
  let g := fun i => a i + b i
  have zero (o : O) : ∑ d ∈ D, inc o d * coeff code f g d = 0 := by
    unfold coeff
    simp only [mul_sum]
    rw [sum_comm]
    have step (i j : T) :
        (∑ d ∈ D, inc o d * (if code i + code j = d then f i * g j else 0)) =
        row o i * f i * (row o j * g j) := by
      simp only [mul_ite, mul_zero, sum_ite_eq, ite_eq_left (mem i j), ← pair]
      ring
    simp_rw [show ∀ i, (∑ d ∈ D, ∑ j, inc o d *
        (if code i + code j = d then f i * g j else 0)) =
        ∑ j, row o i * f i * (row o j * g j) from fun i => by
          rw [sum_comm]; exact sum_congr rfl fun j _ => step i j]
    simp only [← mul_sum, ← sum_mul, f, g, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [← mul_add, mul_comm, ← sq_sub_sq, same o, sub_self]
  have z := eliminate tri _ zero
  rcases no_zero_divisors code inj f g (fun i j => z _ (mem i j)) with h | h
  · exact Or.inl (funext fun i => sub_eq_zero.mp (h i))
  · exact Or.inr (funext fun i => eq_neg_of_add_eq_zero_left (h i))

assert_kernel_only no_zero_divisors
assert_kernel_only eliminate
assert_kernel_only recover
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Phase
