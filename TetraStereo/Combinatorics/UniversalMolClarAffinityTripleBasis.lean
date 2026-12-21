module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchBound

@[expose] public section

/-! # Two-dimensional real spinors and projective spin measurements -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

abbrev Spin := ℝ × ℝ
abbrev Axis := Bool → Spin

def pair (u v : Spin) := u.1*v.1 + u.2*v.2
def quarter (u : Spin) : Spin := (-u.2,u.1)
def embed (u : Spin) (x : Bool) : ℂ := if x then u.2 else u.1

structure Ortho (q : Axis) : Prop where
  unit : ∀ t, pair (q t) (q t) = 1
  exact_sum : ∀ u v, ∑ t, pair u (q t) * pair v (q t) = pair u v

theorem pair_comm (u v : Spin) : pair u v = pair v u := by simp [pair,mul_comm]

theorem contraction (u v : Spin) : link (embed u) (embed v) = (pair u v : ℂ) := by
  simp [embed,link,pair,add_comm]

theorem Ortho.frame {q : Axis} (h : Ortho q) : Frame (fun t => embed (q t)) := by
  let e (x : Bool) : Spin := if x then (0,1) else (1,0)
  have p (x t) : embed (q t) x = (pair (e x) (q t) : ℂ) := by
    cases x <;> simp [embed,pair,e]
  intro x y
  simp only [p,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sum,h.exact_sum]
  cases x <;> cases y <;> simp [e,pair]

theorem Ortho.sum_sq {q : Axis} (h : Ortho q) (u : Spin) :
    ∑ t, pair u (q t) ^ 2 = pair u u := by simp only [sq,h.exact_sum]

def perpendicular (u : Spin) (t : Bool) := if t then quarter u else u

theorem perpendicular_ortho {u : Spin} (h : pair u u = 1) : Ortho (perpendicular u) := by
  constructor
  · intro t
    cases t
    · exact h
    simpa [perpendicular,pair,quarter,add_comm] using h
  intro v w
  simp only [Fintype.sum_bool,perpendicular,ite_true,Bool.false_eq_true,ite_false,quarter,pair]
  unfold pair at h
  linear_combination (v.1*w.1 + v.2*w.2) * h

assert_kernel_only Ortho.frame
assert_kernel_only perpendicular_ortho

end
end TetraStereo.Clar.Affinity.Triple
