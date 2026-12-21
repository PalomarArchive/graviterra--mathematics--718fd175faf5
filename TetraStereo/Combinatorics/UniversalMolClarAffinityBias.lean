module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityDiagonal

@[expose] public section

/-! # A sharper diagonal bound for asymmetric finite local POVMs -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

theorem tangent {x : ℝ} (h : x ≤ 1) : x^3 ≤ x^2/5 + 16*x/25 + 4/25 := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x+2/5))]

theorem cube_bound (f : ∀ l, Frame (F l)) (i j : Site) :
    cube F i j ≤ moment F i j / 5 + 4/25 := by
  have t (u v) := mul_le_mul_of_nonneg_left
    (tangent (le_trans (le_abs_self _) (dot_le F i j u v)))
    (mul_nonneg (weight_ge (F i u)) (weight_ge (F j v)))
  have e (u v) : weight (F i u) * weight (F j v) * (dot F i j u v ^ 2 / 5 +
      16 * dot F i j u v / 25 + 4 / 25) =
      weight (F i u) * weight (F j v) * dot F i j u v ^ 2 / 5 +
        weight (F i u) * (16 * (weight (F j v) * dot F i j u v) / 25) +
        (weight (F i u) * weight (F j v)) * (4/25) := by ring
  have m := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => t u v
  simp only [e,sum_add_distrib,←mul_sum,←sum_mul,←sum_div,centroid f,(f _).mass,mul_one,
    mul_zero,zero_div,add_zero,one_mul] at m
  exact m

def variance (b a : Bool) : ℝ := if b then 1 else if a then 82/75 else 16/15

def remainder (b a : Bool) : ℝ := if b then 0 else if a then (7/15)*(4/25) else 0

theorem refined_diag (f : ∀ l, Frame (F l)) (ij : i ≠ j) (b : Bool)
    (bal : b = true → Balanced (F i)) :
    paired F (fun z => radial F i j z * radial F i j z) ≤
      2 * (variance b (adjacent i j) * moment F i j + remainder b (adjacent i j)) := by
  have m := star_diag f ij b bal
  cases b
  · cases p : adjacent i j
    · norm_num [diagonal,variance,remainder,p,tilt] at m ⊢
      linarith only [m]
    rw [paired,second_avg f ij,second_avg f ij,p]
    norm_num [rate,variance,remainder]
    linarith [cube_bound f i j]
  simpa [diagonal,variance,remainder] using m

assert_kernel_only refined_diag

end
end TetraStereo.Clar.Affinity
