module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleCircular

@[expose] public section

/-! # Two matching amplitudes and their interference at a final outcome -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

namespace Prefix

variable (p : Prefix)

def A (r t : Bool) : ℂ := p.left (p.finish r) * circular t p.x
def B (r t : Bool) : ℂ := p.right (p.finish r) * circular t p.g
def P (r : Bool) : ℝ := p.sqsum (p.finish r) / 32

theorem P_total : ∑ r, p.P r = 1/32 := by
  simp only [P,←sum_div,p.total p.finish_ortho]

theorem A_sq (r t) : Complex.normSq (p.A r t) = p.left (p.finish r)^2 / 2 := by
  rw [A,Complex.normSq_mul,Complex.normSq_ofReal,circular_unit _ p.xx]
  ring

theorem B_sq (r t) : Complex.normSq (p.B r t) = p.right (p.finish r)^2 / 2 := by
  rw [B,Complex.normSq_mul,Complex.normSq_ofReal,circular_unit _ p.gg]
  ring

theorem AB (r t) : (conj (p.A r t) * p.B r t).re = 2 * p.P r := by
  rw [A,B,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,←Complex.ofReal_mul,
    Complex.re_ofReal_mul,circular_pair,P,p.equilibrium]
  change _ * (p.h/2) = _
  ring

theorem weight (r t) :
    Complex.normSq (p.A r t) + Complex.normSq (p.B r t) = 16 * p.P r := by
  rw [p.A_sq,p.B_sq,P,sqsum]
  ring

theorem spread (r t) :
    (Complex.normSq (p.A r t) - Complex.normSq (p.B r t)) ^ 2 =
      (16 * p.P r) ^ 2 * (1-p.u^2/2) := by
  rw [p.A_sq,p.B_sq,P]
  linear_combination p.contrast r / 4

def amp (r t b : Bool) : ℂ :=
  scale b * if b then p.A r t - p.B r t else p.A r t + p.B r t

theorem flip (r b) : p.amp r true b = conj (p.amp r false b) := by
  cases b <;> simp [amp,A,B,circular_flip]

end Prefix

assert_kernel_only Prefix.AB
assert_kernel_only Prefix.spread

end
end TetraStereo.Clar.Affinity.Triple
