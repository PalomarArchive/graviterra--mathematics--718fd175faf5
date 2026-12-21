module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBias

@[expose] public section

/-! # Weighted comparison of off-diagonal radial cross moments -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

theorem young {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| ≤ 1)
    (s t r x y : ℝ) :
    s*t*(2*r) * (c*(x*y)) ≤ (s^2*|r| * b/a)*x^2 + (t^2*|r| * a/b)*y^2 := by
  have z : 2 * |(s*x)*(t*y)| ≤ (s*x)^2*b/a + (t*y)^2*a/b := by
    rw [abs_mul]
    field_simp
    have d := sq_nonneg (|s*x| * b - |t*y| * a)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at d
    linarith only [d]
  calc
    _ ≤ 2 * |(s*x)*(t*y)| * |r| := by
      rw [show s*t*(2*r) * (c*(x*y)) = 2 * ((s*x)*(t*y)) * r * c by ring]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_of_le_one_right (by positivity) hc
    _ ≤ _ := (mul_le_mul_of_nonneg_right z (abs_nonneg r)).trans_eq (by ring)

def integrate (F : Site → Z → Bra) (i j k : Site) (g : Z → Z → Z → ℝ) :=
  ∑ u, weight (F i u) * ∑ v, weight (F j v) * ∑ w, weight (F k w) * g u v w

theorem integrate_le {g h : Z → Z → Z → ℝ} (e : ∀ u v w, g u v w ≤ h u v w) :
    integrate F i j k g ≤ integrate F i j k h := by
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (weight_ge _)
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (weight_ge _)
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (e _ _ _) (weight_ge _)

theorem integrate_linear (a : ℝ) (g : Z → Z → Z → ℝ) :
    integrate F i j k (fun u v w => a * g u v w) = a * integrate F i j k g := by
  simp only [integrate,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem integrate_plus (g h : Z → Z → Z → ℝ) :
    integrate F i j k (fun u v w => g u v w + h u v w) =
      integrate F i j k g + integrate F i j k h := by
  simp only [integrate,mul_add,sum_add_distrib]

theorem integrated_left (f : ∀ l, Frame (F l)) :
    integrate F i j k (fun u v _ => dot F i j u v ^ 2) = moment F i j := by
  simp only [integrate,←sum_mul,(f _).mass,one_mul]
  simp only [mul_sum,moment,dot,mul_assoc]

theorem integrated_right (f : ∀ l, Frame (F l)) :
    integrate F i j k (fun u _ w => dot F i k u w ^ 2) = moment F i k := by
  simp only [integrate,←sum_mul,(f _).mass,one_mul]
  simp only [mul_sum,moment,dot,mul_assoc]

theorem weight_cross (f : ∀ l, Frame (F l)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s t : ℝ) :
    s * t * paired F (fun z => radial F i j z * radial F i k z) ≤
      (s^2 * |tilt (adjacent j k)| * b / a) * moment F i j +
      (t^2 * |tilt (adjacent j k)| * a / b) * moment F i k := by
  rw [star_paired f ij ik jk,←mul_assoc]
  have m := integrate_le (F := F) (i := i) (j := j) (k := k) fun u v w =>
    young ha hb (dot_le F j k v w) s t (tilt (adjacent j k)) (dot F i j u v) (dot F i k u w)
  rw [integrate_plus,integrate_linear,integrate_linear,integrate_linear,
    integrated_left f,integrated_right f] at m
  exact m

assert_kernel_only weight_cross

end
end TetraStereo.Clar.Affinity
