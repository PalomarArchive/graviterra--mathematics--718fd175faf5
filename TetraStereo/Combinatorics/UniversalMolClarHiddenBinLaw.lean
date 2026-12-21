module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCoinOverlap

@[expose] public section

/-! # A finite binomial expectation and its one-trial recursion -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

def mass (t : ℝ) (n i : ℕ) := (n.choose i : ℝ) * (t^i * (1-t)^(n-i))

def avg (t : ℝ) (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (n+1), mass t n i * f i

def variance (t : ℝ) := t*(1-t)

theorem mass_nn (p : 0 ≤ t) (q : t ≤ 1) (n i : ℕ) : 0 ≤ mass t n i := by
  have d := sub_nonneg.mpr q
  unfold mass
  positivity

theorem var_pos (p : 0 < t) (q : t < 1) : 0 < variance t :=
  mul_pos p (sub_pos.mpr q)

theorem var_max (t : ℝ) : variance t ≤ 1/4 := by
  unfold variance
  linarith only [sq_nonneg (2*t-1)]

theorem avg_zero (t : ℝ) (f : ℕ → ℝ) : avg t 0 f = f 0 := by simp [avg,mass]

theorem avg_step (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg t (n+1) f = (1-t) * avg t n f + t * avg t n (fun i => f (i+1)) := by
  let F (i j : ℕ) := (t^i*(1-t)^j)*f i
  change (∑ i ∈ range (n+2), (↑((n+1).choose i) * (t^i*(1-t)^(n+1-i))) * f i) = _
  simp only [avg,mass,mul_assoc,mul_sum]
  rw [show (∑ i ∈ range (n+2), ((n+1).choose i:ℝ) * (t^i*((1-t)^(n+1-i)*f i))) =
      ∑ i ∈ range (n+2), ((n+1).choose i:ℝ) * F i (n+1-i) by simp [F,mul_assoc],
    Finset.sum_choose_succ_mul F]
  congr 1
  · refine sum_congr rfl fun i u => ?_
    have m : n+1-i = n-i+1 := by have := mem_range.mp u; omega
    rw [m]
    simp only [F,pow_succ]
    ring
  refine sum_congr rfl fun i _ => ?_
  simp only [F,pow_succ]
  ring

theorem avg_const (t : ℝ) (n : ℕ) (a : ℝ) : avg t n (fun _ => a) = a := by
  induction n with
  | zero => exact avg_zero _ _
  | succ n ih =>
    rw [avg_step,ih]
    ring

theorem avg_mono (p : 0 ≤ t) (q : t ≤ 1) {f g : ℕ → ℝ}
    (h : ∀ i, f i ≤ g i) (n : ℕ) : avg t n f ≤ avg t n g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (mass_nn p q n i)

assert_kernel_only avg_step

end Bin

end
end TetraStereo.Clar.Hidden
