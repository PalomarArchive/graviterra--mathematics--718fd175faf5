module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchMean

@[expose] public section

/-! # Prefix-restricted conditional averaging -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {r : Plan Site Z}

def refresh (i : Site) : Equiv.Perm ((Site → Z) × Z) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype Z] in
theorem balance (F : Site → Z → Bra) (i : Site) (z : Site → Z) (x : Z) :
    prior F (Function.update z i x) * weight (F i (z i)) =
      prior F z * weight (F i x) := by
  have e : (∏ j ∈ univ.erase i, weight (F j (Function.update z i x j))) =
      ∏ j ∈ univ.erase i, weight (F j (z j)) := by
    exact prod_congr rfl fun j h => by simp [(mem_erase.mp h).1]
  rw [prior,prior,←mul_prod_erase _ _ (mem_univ i),
    ←mul_prod_erase univ (fun j => weight (F j (z j))) (mem_univ i),e,
    Function.update_self]
  ring

theorem resample (f : ∀ j, Frame (F j)) (i : Site)
    (g : (Site → Z) → ℝ) :
    (∑ z, prior F z * ∑ x, weight (F i x) * g (Function.update z i x)) =
      ∑ z, prior F z * g z := by
  let r (p : (Site → Z) × Z) := prior F p.1 * weight (F i p.2) * g p.1
  have u := Equiv.sum_comp (refresh i) r
  simp only [r,refresh,Equiv.coe_fn_mk,Fintype.sum_prod_type,balance,←sum_mul,
    ←mul_sum,(f i).mass,mul_one] at u
  simpa only [mul_sum,mul_assoc] using u

def masked (T : Mask) (F : Site → Z → Bra) (z : Site → Z) :=
  prior F z * |probe (viewRay F z) T|

theorem monotone (f : ∀ j, Frame (F j)) {T : Mask} {i : Site} (h : i ∉ T)
    {E : Finset (Site → Z)} (closed : ∀ z x, Function.update z i x ∈ E ↔ z ∈ E) :
    (∑ z ∈ E, masked T F z) ≤ ∑ z ∈ E, masked (insert i T) F z := by
  let g (z) := if z ∈ E then |probe (viewRay F z) (insert i T)| else 0
  have u := resample f i g
  simp only [g,closed,mul_ite,mul_zero,←ite_sum_zero,←sum_filter,filter_mem_eq_inter,univ_inter] at u
  apply le_trans _ u.le
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (prior_ge _ _)
  rw [←mean_probe f z h]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  simp only [abs_mul,abs_of_nonneg (weight_ge _)]

assert_kernel_only monotone

end
end TetraStereo.Clar.Affinity.Batch
