module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityCentered

@[expose] public section

/-! # The measured pair inner product and its first moments -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

def dot (F : Site → Z → Bra) (i j : Site) (u v : Z) : ℝ :=
  inner (axis i (F i u)) (axis j (F j v))

def radial (F : Site → Z → Bra) (i j : Site) (z : Site → Z) : ℝ := dot F i j (z i) (z j)

def avg (F : Site → Z → Bra) (b : Bool) (g : (Site → Z) → ℝ) := ∑ z, law F b z * g z

def paired (F : Site → Z → Bra) (g : (Site → Z) → ℝ) := avg F false g + avg F true g

omit [Fintype Z] in
theorem dot_le (F : Site → Z → Bra) (i j : Site) (u v : Z) : |dot F i j u v| ≤ 1 :=
  abs_le.mpr ⟨inner_lower (axis_le _ _) (axis_le _ _),inner_upper (axis_le _ _) (axis_le _ _)⟩

theorem centroid (f : ∀ l, Frame (F l)) (i j : Site) (u : Z) :
    ∑ v, weight (F j v) * dot F i j u v = 0 := (f j).center_axis _ _

theorem paired_sum (g : (Site → Z) → ℝ) :
    paired F g = ∑ z, (law F false z + law F true z) * g z := by
  simp only [paired,avg,add_mul,sum_add_distrib]

theorem avg_pair (f : ∀ l, Frame (F l)) (ij : i ≠ j) (b : Bool) (g : Z → Z → ℝ) :
    avg F b (fun z => g (z i) (z j)) =
      ∑ u, ∑ v, weight (F i u) * weight (F j v) *
        (1 + rate (adjacent i j) b * dot F i j u v) * g u v := by
  simp only [←pairMass_eq f ij _ _ b,dot,pairMass,event,sum_filter,sum_mul,ite_mul,zero_mul]
  have t (u : Z) : (∑ v, ∑ z : Site → Z, if z i = u ∧ z j = v then law F b z * g u v else 0) =
      ∑ z : Site → Z, ∑ v, if z i = u ∧ z j = v then law F b z * g u v else 0 := sum_comm
  simp_rw [t]
  rw [sum_comm]
  simp [avg,ite_and]

theorem first_radial (f : ∀ l, Frame (F l)) (ij : i ≠ j) (b : Bool) :
    avg F b (radial F i j) = rate (adjacent i j) b * moment F i j := by
  unfold radial
  rw [avg_pair f ij b (dot F i j)]
  have e (u v) : weight (F i u) * weight (F j v) *
      (1 + rate (adjacent i j) b * dot F i j u v) * dot F i j u v =
      weight (F i u) * (weight (F j v) * dot F i j u v) +
        rate (adjacent i j) b * (weight (F i u) * weight (F j v) * dot F i j u v ^ 2) := by ring
  simp only [e,sum_add_distrib,←mul_sum,centroid f,mul_zero,zero_add]
  rfl

theorem moment_ge (F : Site → Z → Bra) (i j : Site) : 0 ≤ moment F i j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (weight_ge _) (weight_ge _)) (sq_nonneg _)

assert_kernel_only first_radial

end
end TetraStereo.Clar.Affinity
