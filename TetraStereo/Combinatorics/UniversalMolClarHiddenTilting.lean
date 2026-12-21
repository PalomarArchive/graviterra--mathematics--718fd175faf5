module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenRates

@[expose] public section

/-! # The same exponential factor at the crossing of the two likelihoods -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
namespace Bin
variable {p q t : ℝ} {n j : ℕ}

theorem factor_pos (p t : ℝ) : 0 < factorAt p t := Real.exp_pos _

theorem meet_factor (a : 0 < q) (e : q < p) (b : p < 1) :
    factorAt p (meet p q) = factorAt q (meet p q) := by
  let x := meet p q
  have s : x * tilt p q = -Real.log ((1-p)/(1-q)) := div_mul_cancel₀ _ (tilt_pos a e b).ne'
  have u := meet_inside a e b
  have f : chord p x x - chord q x x = chord p q x := by
    have c := a.trans e
    have d := e.trans b
    have h : 0 < x := a.trans u.1
    have k : x < 1 := u.2.trans b
    have g := sub_pos.mpr b
    have j := sub_pos.mpr d
    have l := sub_pos.mpr k
    simp only [chord,Real.log_div c.ne' h.ne',Real.log_div a.ne' h.ne',
      Real.log_div c.ne' a.ne',Real.log_div g.ne' l.ne',Real.log_div j.ne' l.ne',
      Real.log_div g.ne' j.ne']
    ring
  have t : chord p q x = 0 := by
    unfold chord
    unfold tilt at s
    linarith only [s]
  exact congrArg Real.exp (sub_eq_zero.mp (f.trans t))

theorem factor_lt (a : 0 < q) (e : q < p) (b : p < 1) :
    factorAt p (meet p q) < 1 := by
  have u := meet_inside a e b
  exact Real.exp_lt_one_iff.mpr (chord_neg (a.trans e) b (a.trans u.1)
    (u.2.trans b) u.2.ne')

theorem mass_tilt (a : 0 < p) (b : p < 1) (c : 0 < t) (d : t < 1) (h : j ≤ n) :
    mass p n j = factorAt p t ^ n * mass t n j * Real.exp (tilt p t * centered t n j) := by
  have z : n * chord p t t + tilt p t * centered t n j =
      j * Real.log (p/t) + ((n-j:ℕ):ℝ) * Real.log ((1-p)/(1-t)) := by
    rw [Nat.cast_sub h]
    unfold chord tilt centered
    ring
  have u : t * Real.exp (Real.log (p/t)) = p := by
    rw [Real.exp_log (div_pos a c),mul_div_cancel₀ _ c.ne']
  have f : (1-t) * Real.exp (Real.log ((1-p)/(1-t))) = 1-p := by
    rw [Real.exp_log (div_pos (sub_pos.mpr b) (sub_pos.mpr d)),mul_div_cancel₀ _ (sub_pos.mpr d).ne']
  rw [factorAt,←Real.exp_natCast_mul,mul_right_comm _ (mass t n j),←Real.exp_add,z,
    Real.exp_add,Real.exp_natCast_mul,Real.exp_natCast_mul]
  unfold mass
  have a₁ := congrArg (·^j) u
  have a₂ := congrArg (·^(n-j)) f
  rw [←a₁,←a₂,mul_pow,mul_pow]
  ring

assert_kernel_only meet_factor
assert_kernel_only factor_lt
assert_kernel_only mass_tilt

end Bin

end
end TetraStereo.Clar.Hidden
