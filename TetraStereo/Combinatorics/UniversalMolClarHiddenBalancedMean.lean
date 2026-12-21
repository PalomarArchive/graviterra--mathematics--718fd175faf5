module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenAxisMean

@[expose] public section

/-! # Factoring the second harmonic across all labeled tiles -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

def Layout.hinges (r : Bool) (F : Sites I → Bool → Bra) : Prop :=
  ∀ k, Hinge r (l.front F k)

def Layout.curve (F : Sites I → Bool → Bra) (z : Bits I) :=
  swing (observed F (l.branch false) z) (observed F (l.branch true) z)

theorem Layout.curve_factor (F : Sites I → Bool → Bra) (z : Bits I) :
    l.curve F z = (∏ k, second (l.front F k) ((l.groups z).1 k)) *
        (∏ j, (l.residual F j ((l.groups z).2 j):ℂ)) := by
  have h (b) := l.factor (gauge F) z b
  simp only [gauge_gauge] at h
  rw [Layout.curve,h,h,swing_mul,swing_prod,swing_self]
  simp only [Layout.front,second,map_prod,Complex.ofReal_prod,Layout.residual]

theorem Layout.curve_mean (f : ∀ i, Frame (F i)) (h : l.hinges r F)
    (c : Fin n → Bool) :
    0 ≤ ∑ z, (l.curve F z).re * l.project (fun _ => marker r) z c := by
  let M (k) (z) := second (l.front F k) z * (marker r z (c k) : ℂ)
  let U (j) (z : Bool → Bool) := (l.residual F j z : ℂ)
  have d (j : J) : (∑ z, U j z) = 1 := by
    simp only [U,←Complex.ofReal_sum,l.residual_sum f,Complex.ofReal_one]
  have p := l.total M U
  simp only [d,prod_const_one,mul_one] at p
  have a := AxisMean.prod univ (fun k => ∑ z, M k z) (fun k => (h k).average (c k))
  rw [←p] at a
  apply a.1.trans_eq
  rw [Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  have w (x : ℂ) (a : ℝ) : (x*(a:ℂ)).re = x.re*a := by simp
  rw [←w,l.curve_factor,Layout.project,Complex.ofReal_prod]
  simp only [M,U,prod_mul_distrib]
  congr 1
  ring

assert_kernel_only Layout.curve_mean

end
end TetraStereo.Clar.Hidden
