module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchLift

@[expose] public section

/-! # Total variation controls the adaptive Hellinger affinity -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {r : Plan Site Z}

def affinity (r : Plan Site Z) :=
  ∑ z, ‖block (r.setting z) false z‖ * ‖block (r.setting z) true z‖

def delta (r : Plan Site Z) :=
  ∑ z, |law (r.setting z) false z - law (r.setting z) true z|

theorem Plan.Valid.delta_sq (h : r.Valid) : delta r ^ 2 ≤ 8*(1-affinity r) := by
  let a (z) := ‖block (r.setting z) false z‖
  let b (z) := ‖block (r.setting z) true z‖
  have p : (∑ z, a z^2) = 1 := by
    simpa only [law,Complex.normSq_eq_norm_sq,a] using h.law_unit false
  have q : (∑ z, b z^2) = 1 := by
    simpa only [law,Complex.normSq_eq_norm_sq,b] using h.law_unit true
  have e : delta r = ∑ z, |a z-b z| * (a z+b z) := by
    refine sum_congr rfl fun z _ => ?_
    have u : 0 ≤ a z+b z := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [←abs_of_nonneg u,←abs_mul,mul_comm,←sq_sub_sq]
    simp only [a,b,law,Complex.normSq_eq_norm_sq]
  have d : ∑ z, |a z-b z|^2 = 2*(1-affinity r) := by
    simp only [sq_abs,sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,p,q,←mul_sum]
    unfold affinity a b
    ring
  have u : (∑ z, (a z+b z)^2) ≤ 4 := by
    have s (z) : (a z+b z)^2 ≤ 2*a z^2+2*b z^2 := by linarith only [sq_nonneg (a z-b z)]
    apply (sum_le_sum fun z _ => s z).trans_eq
    rw [sum_add_distrib,←mul_sum,←mul_sum,p,q]
    norm_num
  rw [e]
  apply (sum_mul_sq_le_sq_mul_sq univ (fun z => |a z-b z|) (fun z => a z+b z)).trans
  apply (mul_le_mul_of_nonneg_left u (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
  rw [d]; ring

def ceiling : ℝ := Fintype.card Mask * (15/4)

theorem ceiling_pos : 0 < ceiling := by unfold ceiling; positivity

theorem Plan.Valid.gap {d : ℝ} (h : r.Valid)
    (e : ∀ A u, (∀ i, inner (u i) (u i) = 1) → d ≤ defects A u) :
    d ≤ ceiling * delta r := by
  have v :
      d ≤ ∑ z, prior (r.setting z) z * defects r.mask (viewRay (r.setting z) z) := by
    calc
      _ = ∑ z, prior (r.setting z) z * d := by rw [←sum_mul,h.total,one_mul]
      _ ≤ _ := sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_left (e _ _ (fun _ => ray_unit _ _)) (prior_ge _ _)
  rw [ceiling,mul_assoc]
  exact v.trans h.mean_defect

assert_kernel_only Plan.Valid.delta_sq
assert_kernel_only Plan.Valid.gap

end
end TetraStereo.Clar.Affinity.Batch
