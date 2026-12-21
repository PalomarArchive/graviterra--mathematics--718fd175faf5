module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityAsymmetry

@[expose] public section

/-! # Using the two variance bounds in complementary regimes -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem balanced_aux {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 3 ≤ x+y)
    (hu : u ≤ x^2/4) (f : v ≤ x + 21/16*y + x^2/12)
    (g : v ≤ x + 5/4*y + x^2/12 + u/12) :
    v ≤ 5/12 * (x+y)^2 := by
  have a : x+y+(x+y)^2/12 ≤ 5/12*(x+y)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h (add_nonneg hx hy)]
  apply le_trans _ a
  rcases le_total (3/4) x with e|e
  · linarith only [f,mul_le_mul_of_nonneg_left (add_le_add h e) hy]
  have b : x/4 ≤ y := by linarith only [e,h]
  linarith only [g,hu,mul_le_mul_of_nonneg_left b hx,mul_le_mul_of_nonneg_left h hy]

theorem balanced_variance (f : ∀ i, Frame (F i)) (g : ∀ i, Balanced (F i)) :
    variance F ≤ 5/12 * (outerMass F + innerMass F)^2 := by
  apply balanced_aux (outer_ge F) (inner_ge F) (welch_cyclic f) (parallel_bound F)
  · linarith only [first_budget f,skew_balanced g]
  linarith only [second_budget f,skew_balanced g]

theorem blend_step {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (v : ℝ) :
    ((Real.sqrt p + Real.sqrt q)*v)^2 ≤
      64/15 * ((5*p+3*q)/8 * v^2) := by
  have h := sq_nonneg (5*Real.sqrt p - 3*Real.sqrt q)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq] at h
  rw [mul_pow,add_sq,Real.sq_sqrt hp,Real.sq_sqrt hq]
  linarith only [mul_nonneg h (sq_nonneg v)]

assert_kernel_only balanced_variance

end
end TetraStereo.Clar.Affinity.Cyclic
