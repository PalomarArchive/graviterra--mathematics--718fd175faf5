module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTriplePrefix

@[expose] public section

/-! # The third real axis balances squared norms on the two remaining spins -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

namespace Prefix

variable (p : Prefix)

theorem finish_exists : ∃ q, Ortho q ∧
    ∀ t, p.sqsum (q t) = 8 * p.h * p.left (q t) * p.right (q t) := by
  let f (r : Spin) := p.sqsum r - 8*p.h*p.left r*p.right r
  let m := 8*p.h*p.a*p.b
  let A := p.a^2 * p.g.1^2 + p.b^2 * p.e.1^2 - m * p.g.1 * p.e.1
  let B := 2*(p.a^2*p.g.1*p.g.2 + p.b^2*p.e.1*p.e.2) -
    m * (p.g.1*p.e.2+p.g.2*p.e.1)
  let C := p.a^2 * p.g.2^2 + p.b^2 * p.e.2^2 - m * p.g.2 * p.e.2
  have e (u) : f u = quad A B C u := by
    simp only [f,A,B,C,quad,sqsum,left,right,m,pair]
    ring
  have s : A+C = 0 := by
    calc
      _ = p.a^2 * pair p.g p.g + p.b^2 * pair p.e p.e - m * pair p.g p.e := by
        simp only [A,C,pair]; ring
      _ = _ := by rw [p.gg,p.ee,mul_one,mul_one,p.mass]; exact sub_eq_zero.mpr p.balance.symm
  obtain ⟨q,h,b⟩ := balanced_axis A B C e s
  exact ⟨q,h,fun t => sub_eq_zero.mp (b t)⟩

def finish := p.finish_exists.choose

theorem finish_ortho : Ortho p.finish := p.finish_exists.choose_spec.1

theorem equilibrium (t) :
    p.sqsum (p.finish t) = 8 * p.h * p.left (p.finish t) * p.right (p.finish t) :=
  p.finish_exists.choose_spec.2 t

theorem contrast (t) :
    (p.left (p.finish t) ^ 2 - p.right (p.finish t) ^ 2) ^ 2 =
      p.sqsum (p.finish t) ^ 2 * (1-p.u^2/2) := by
  have q : p.sqsum (p.finish t) ^ 2 * (p.u ^ 2/2) =
      4 * (p.left (p.finish t)) ^ 2 * (p.right (p.finish t)) ^ 2 := by
    rw [p.equilibrium t]
    linear_combination 4 * p.left (p.finish t)^2 * p.right (p.finish t)^2 * p.reciprocal
  rw [mul_sub,mul_one,q,sqsum]
  ring

end Prefix

assert_kernel_only Prefix.finish_ortho
assert_kernel_only Prefix.equilibrium
assert_kernel_only Prefix.contrast

end
end TetraStereo.Clar.Affinity.Triple
