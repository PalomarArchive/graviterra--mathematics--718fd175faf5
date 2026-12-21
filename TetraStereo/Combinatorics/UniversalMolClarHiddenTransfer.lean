module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTilt

@[expose] public section

/-! # Cauchy bounds for the binary output and the expected continuation cost -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K] {P Q : K → ℝ} {A B : K → Result} {k c : ℕ} {δ : ℝ}

def geom (a b : ℝ) := Real.sqrt a * Real.sqrt b
theorem geom_ge (a b : ℝ) : 0 ≤ geom a b := by unfold geom; positivity

def signal (x y : Result) :=
  geom x.accept y.accept + geom (1-x.accept) (1-y.accept)

theorem coarse_geom (p : Distribution P) (q : Distribution Q)
    {U V : K → ℝ} (u : ∀ z, 0 ≤ U z) (v : ∀ z, 0 ≤ V z) :
    (∑ z, geom (P z) (Q z) * geom (U z) (V z)) ≤ geom (average P U) (average Q V) := by
  let r z := Real.sqrt (P z * U z)
  let s z := Real.sqrt (Q z * V z)
  have m (z) : geom (P z) (Q z) * geom (U z) (V z) = r z * s z := by
    rw [geom,geom,show r z = _ from Real.sqrt_mul (p.1 z) (U z),
      show s z = _ from Real.sqrt_mul (q.1 z) (V z)]
    ring
  simp only [m]
  apply le_of_sq_le_sq _ (geom_ge _ _)
  rw [geom,mul_pow,Real.sq_sqrt (average_ge p u),Real.sq_sqrt (average_ge q v)]
  simpa only [r,s,fun z => Real.sq_sqrt (mul_nonneg (p.1 z) (u z)),
    fun z => Real.sq_sqrt (mul_nonneg (q.1 z) (v z)),average] using
    sum_mul_sq_le_sq_mul_sq univ r s

theorem coarse_signal (p : Distribution P) (q : Distribution Q) (a : ∀ z, Proper k (A z))
    (b : ∀ z, Proper k (B z)) (c : ℕ) :
    (∑ z, geom (P z) (Q z) * signal (A z) (B z)) ≤ signal (mix P A c) (mix Q B c) := by
  have u := coarse_geom p q (fun z => (a z).lower) (fun z => (b z).lower)
  have w := coarse_geom p q (fun z => sub_nonneg.mpr (a z).upper)
    (fun z => sub_nonneg.mpr (b z).upper)
  simp only [average,mul_sub,mul_one,sum_sub_distrib,p.2,q.2] at w
  simp only [signal,mul_add,sum_add_distrib]
  exact add_le_add u w

theorem add_geom {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c + geom a b ≤ geom (c+a) (c+b) := by
  apply le_of_sq_le_sq _ (geom_ge _ _)
  have u : 2 * geom a b ≤ a+b := by
    unfold geom
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b),Real.sq_sqrt ha,Real.sq_sqrt hb]
  rw [add_sq,geom,geom,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,
    Real.sq_sqrt (add_nonneg hc ha),Real.sq_sqrt (add_nonneg hc hb)]
  unfold geom at u
  linarith only [mul_le_mul_of_nonneg_left u hc]

theorem coarse_cost (p : Distribution P) (q : Distribution Q) (a : ∀ z, Proper k (A z))
    (b : ∀ z, Proper k (B z)) (c : ℕ) :
    c + (∑ z, geom (P z) (Q z) * geom (A z).copies (B z).copies) ≤
      geom (mix P A c).copies (mix Q B c).copies := by
  have u := coarse_geom p q (fun z => (a z).paid) (fun z => (b z).paid)
  exact (add_le_add le_rfl u).trans (add_geom (average_ge p (fun z => (a z).paid))
    (average_ge q (fun z => (b z).paid)) (Nat.cast_nonneg _))

assert_kernel_only coarse_signal
assert_kernel_only coarse_cost

end
end TetraStereo.Clar.Hidden
