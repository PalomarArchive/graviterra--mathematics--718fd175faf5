module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenRepeat
public import TetraStereo.Combinatorics.UniversalMolClarAffinityQuad

@[expose] public section

/-! # An exact conversion from total variation to squared Hellinger loss -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

private theorem norm_real {w : ℂ} (h : w.im = 0) : ‖w‖ = |w.re| := by
  have e : (w.re:ℂ) = w := Complex.ext rfl (by exact h.symm)
  exact (congrArg (‖·‖) e.symm).trans ((Complex.norm_real _).trans (Real.norm_eq_abs _))

private theorem total (x y : ℂ) :
    Complex.normSq (Quantum.Dimer.d * (x+y)) + Complex.normSq (Quantum.Dimer.d * (x-y)) =
      ‖x‖^2 + ‖y‖^2 := by
  have d : Complex.normSq Quantum.Dimer.d = 1/2 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Quantum.Dimer.d_real,Quantum.Dimer.d_sq];norm_num
  rw [Complex.normSq_mul,Complex.normSq_mul,d,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private theorem rate_identity {p q r u v : ℝ}
    (a : 0 ≤ p) (b : 0 ≤ q) (h : 0 ≤ r) (g : r ≤ 1)
    (e : p+q = (r*v)^2 + v^2) (d : |p-q|/2 = u) (f : u = (r*v)*v) :
    (Real.sqrt p - Real.sqrt q)^2 = 2*r*u := by
  have j : Real.sqrt p * Real.sqrt q = (1-r^2)*v^2/2 := by
    apply (sq_eq_sq₀ (by positivity) (by
      have w := sub_nonneg.mpr (pow_le_one₀ h g (n := 2));positivity)).mp
    rw [mul_pow,Real.sq_sqrt a,Real.sq_sqrt b]
    have t : (p-q)^2 = (2*((r*v)*v))^2 := by
      rw [←sq_abs,←f,←d];ring
    linarith only [t,congrArg (· ^ 2) e]
  rw [sub_sq,Real.sq_sqrt a,Real.sq_sqrt b]
  rw [f]
  linarith only [j,e]

theorem split_identity {x y : ℂ} {r : ℝ} (h : 0 ≤ r) (g : r ≤ 1) (w : Affinity.Regular r x y) :
    (Real.sqrt (Complex.normSq (Quantum.Dimer.d * (x+y))) -
      Real.sqrt (Complex.normSq (Quantum.Dimer.d * (x-y)))) ^ 2 = 2 * r * |(conj x * y).re| := by
  by_cases u : (conj x*y).re = 0
  · have e := visibility x y
    rw [u,abs_zero,div_eq_zero_iff] at e
    simp only [abs_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,or_false] at e
    rw [e,u];simp
  have m : conj x * y ≠ 0 := fun a => u (by rw [a];rfl)
  have t := w.ratio ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mp (left_ne_zero_of_mul m))
    (right_ne_zero_of_mul m)
  have k := total x y
  rw [t] at k
  refine rate_identity (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) h g k (visibility x y) ?_
  rw [←norm_real (w.phase.resolve_left u),norm_mul,Complex.norm_conj,t]

assert_kernel_only split_identity

end
end TetraStereo.Clar.Hidden
