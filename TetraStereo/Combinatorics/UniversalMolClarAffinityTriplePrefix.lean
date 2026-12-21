module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleSplit

@[expose] public section

/-! # Scalar product identities for every four-spin history -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

structure Prefix where
  i : Bool
  j : Bool
  k : Bool
  l : Bool

namespace Prefix

variable (p : Prefix)

def e := zAxis p.i
def x := xAxis p.j
def f := split p.e p.x p.k
def g := split p.e p.x p.l
def a := pair p.e p.f
def b := pair p.x p.f
def h := pair p.x p.g
def u := pair p.e p.g

theorem ee : pair p.e p.e = 1 := zOrtho.unit _
theorem xx : pair p.x p.x = 1 := xOrtho.unit _
theorem gg : pair p.g p.g = 1 := (split_ortho _ _).unit _

theorem mass : p.a ^ 2 + p.b ^ 2 = 1 := split_sum p.ee p.xx p.k

theorem balance : 8 * p.h * p.a * p.b * pair p.g p.e = 1 := by
  have e : p.a * p.b = pair p.e p.x / 2 := split_pair _ _ _
  have g : pair p.g p.e * p.h = pair p.e p.x / 2 := by
    rw [pair_comm]; exact split_pair _ _ _
  have z : pair p.e p.x ^ 2 = 1/2 := zx _ _
  calc
    _ = 8 * (p.a * p.b) * (pair p.g p.e * p.h) := by ring
    _ = _ := by rw [e,g]; linarith

theorem reciprocal : 8 * p.u^2 * p.h^2 = 1 := by
  have t : p.u * p.h = pair p.e p.x / 2 := split_pair _ _ _
  have z : pair p.e p.x ^ 2 = 1/2 := zx _ _
  rw [mul_assoc,←mul_pow,t]
  linarith

def left (r : Spin) := p.a * pair p.g r
def right (r : Spin) := p.b * pair p.e r
def sqsum (r : Spin) := p.left r ^ 2 + p.right r ^ 2

theorem total {q : Axis} (hq : Ortho q) : ∑ t, p.sqsum (q t) = 1 := by
  simp only [sqsum,left,right,mul_pow,sum_add_distrib,←mul_sum,hq.sum_sq,p.ee,p.gg,
    mul_one,p.mass]

end Prefix

assert_kernel_only Prefix.balance
assert_kernel_only Prefix.reciprocal
assert_kernel_only Prefix.total

end
end TetraStereo.Clar.Affinity.Triple
