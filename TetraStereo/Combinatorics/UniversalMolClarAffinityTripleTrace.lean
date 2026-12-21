module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleBasis

@[expose] public section

/-! # Trace-zero quadratic forms admit a real projective balancing axis -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def quad (a b c : ℝ) (u : Spin) := a*u.1^2 + b*u.1*u.2 + c*u.2^2

theorem balanced_vector (a b : ℝ) :
    ∃ u : Spin, pair u u = 1 ∧ quad a b (-a) u = 0 := by
  by_cases ha : a = 0
  · exact ⟨(1,0),by simp [pair],by simp [quad,ha]⟩
  let m := 2*a
  let n := b + Real.sqrt (b^2+4*a^2)
  have e : quad a b (-a) (m,n) = 0 := by
    simp only [quad,m,n]
    linear_combination -a * Real.sq_sqrt (show 0 ≤ b^2+4*a^2 by positivity)
  let r := Real.sqrt (m^2+n^2)
  have t : 0 < m^2+n^2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (show m ≠ 0 from mul_ne_zero (by norm_num) ha)) (sq_nonneg n)
  have h : r^2 = m^2+n^2 := Real.sq_sqrt t.le
  have p : r ≠ 0 := (Real.sqrt_pos.mpr t).ne'
  refine ⟨(m/r,n/r),?_,?_⟩
  · simp only [pair]
    field_simp
    linarith
  simp only [quad] at e ⊢
  field_simp
  linarith

theorem trace_zero (a b c : ℝ) (h : a + c = 0) :
    ∃ q, Ortho q ∧ ∀ t, quad a b c (q t) = 0 := by
  rw [show c = -a by linarith]
  obtain ⟨u,p,e⟩ := balanced_vector a b
  refine ⟨perpendicular u,perpendicular_ortho p,?_⟩
  intro t
  cases t
  · exact e
  change quad a b (-a) (quarter u) = 0
  simp only [quad,quarter] at e ⊢
  linarith

theorem balanced_axis {f : Spin → ℝ} (a b c : ℝ)
    (e : ∀ u, f u = quad a b c u) (t : a + c = 0) :
    ∃ q, Ortho q ∧ ∀ s, f (q s) = 0 := by
  obtain ⟨q,p,h⟩ := trace_zero a b c t
  exact ⟨q,p,fun s => (e _).trans (h s)⟩

assert_kernel_only trace_zero
assert_kernel_only balanced_axis

end
end TetraStereo.Clar.Affinity.Triple
