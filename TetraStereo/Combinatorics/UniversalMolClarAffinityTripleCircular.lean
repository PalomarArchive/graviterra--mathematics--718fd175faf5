module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleFinish

@[expose] public section

/-! # The simultaneous Y measurement supplies conjugate phase partners -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def yAxis (t b : Bool) : ℂ :=
  (d:ℂ) * if b then (if t then -Complex.I else Complex.I) else 1

theorem yFrame : Frame yAxis := by
  have h : (d:ℂ) * d = 1/2 := by rw [←Complex.ofReal_mul,d_sq]; norm_num
  intro x y
  cases x <;> cases y <;>
    simp [yAxis,h]
  ring_nf
  simp [sq,h,Complex.I_mul_I]

def circular (t : Bool) (u : Spin) := link (yAxis t) (embed u)

theorem circular_flip (u : Spin) : circular true u = conj (circular false u) := by
  simp [circular,link,yAxis,embed]

theorem circular_pair (t : Bool) (u v : Spin) :
    (conj (circular t u) * circular t v).re = pair u v / 2 := by
  cases t <;> simp [circular,link,yAxis,embed,Complex.mul_re,Complex.mul_im,pair] <;>
    linear_combination (u.1*v.1+u.2*v.2) * d_sq

theorem circular_unit (t : Bool) {u : Spin} (h : pair u u = 1) :
    Complex.normSq (circular t u) = 1/2 := by
  simpa only [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,h] using
    circular_pair t u u

assert_kernel_only yFrame
assert_kernel_only circular_pair

end
end TetraStereo.Clar.Affinity.Triple
