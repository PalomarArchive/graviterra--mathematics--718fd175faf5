module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleTrace

@[expose] public section

/-! # Two real first-round outcomes and a shared orthogonal second axis -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def d : ℝ := (Real.sqrt 2)⁻¹
def zAxis := perpendicular (1,0)
def xAxis := perpendicular (d,d)

theorem d_sq : d*d = 1/2 := by
  unfold d
  rw [←sq,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem zOrtho : Ortho zAxis := perpendicular_ortho (by simp [pair])

theorem xOrtho : Ortho xAxis := perpendicular_ortho (by simp only [pair,d_sq]; norm_num)

theorem zx (i j : Bool) : pair (zAxis i) (xAxis j) ^ 2 = 1/2 := by
  cases i <;> cases j <;> simp [zAxis,xAxis,perpendicular,quarter,pair,sq,d_sq]

theorem split_exists (e x : Spin) :
    ∃ q, Ortho q ∧ ∀ i, pair e (q i) * pair x (q i) = pair e x / 2 := by
  let f (u : Spin) := pair e u * pair x u - pair e x/2*pair u u
  obtain ⟨q,h,p⟩ := balanced_axis (f := f)
    (e.1*x.1-pair e x/2) (e.1*x.2+e.2*x.1) (e.2*x.2-pair e x/2)
    (by intro u; dsimp only [f,pair,quad]; ring) (by unfold pair;ring)
  refine ⟨q,h,fun t => ?_⟩
  have s := p t
  simpa only [f,h.unit,mul_one,sub_eq_zero] using s

def split (e x : Spin) := (split_exists e x).choose

theorem split_ortho (e x : Spin) : Ortho (split e x) := (split_exists e x).choose_spec.1

theorem split_pair (e x : Spin) (i : Bool) :
    pair e (split e x i) * pair x (split e x i) = pair e x/2 :=
  (split_exists e x).choose_spec.2 i

theorem split_sum {e x : Spin} (he : pair e e = 1) (hx : pair x x = 1) (i : Bool) :
    pair e (split e x i) ^ 2 + pair x (split e x i) ^ 2 = 1 := by
  let f := split e x i
  have gram : pair e e * pair x x * pair f f +
      2 * pair e x * (pair e f * pair x f) - pair e e * pair x f^2 -
      pair x x * pair e f^2 - pair f f * pair e x^2 = 0 := by
    unfold pair; ring
  unfold f at gram
  rw [he,hx,(split_ortho e x).unit i,split_pair] at gram
  linarith

assert_kernel_only zx
assert_kernel_only split_pair
assert_kernel_only split_sum

end
end TetraStereo.Clar.Affinity.Triple
