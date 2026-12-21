module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchResample

@[expose] public section

/-! # Marginalizing through adaptive choices -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {r : Plan Site Z}

def Plan.mask (r : Plan Site Z) := univ.filter fun i => r.early i = true

omit [Fintype Z] in
theorem Plan.mem_mask (r : Plan Site Z) (i : Site) : i ∈ r.mask ↔ r.early i = true := by
  simp [mask]

theorem Plan.closed (r : Plan Site Z) (y) {i} (h : i ∉ r.mask) (z : Site → Z) (x : Z) :
    Function.update z i x ∈ r.stage y ↔ z ∈ r.stage y := by
  have t : r.prefix (Function.update z i x) = r.prefix z := by
    funext j
    by_cases p : j = i
    · subst j
      simp only [r.mem_mask] at h
      simp [Plan.prefix,report,h]
    simp [Plan.prefix,report,p]
  rw [mem_stage,mem_stage,t]

theorem enlarge (f : ∀ j, Frame (F j)) {T : Mask}
    {E : Finset (Site → Z)}
    (c : ∀ i ∉ T, ∀ z x, Function.update z i x ∈ E ↔ z ∈ E)
    (U : Mask) : (∑ z ∈ E, masked T F z) ≤ ∑ z ∈ E, masked (U ∪ T) F z := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U _ ih =>
    rw [insert_union]
    by_cases e : i ∈ U ∪ T
    · rwa [insert_eq_of_mem e]
    exact ih.trans (monotone f e (c i (fun t => e (mem_union_right U t))))

theorem Plan.Valid.late (h : r.Valid) {T : Mask} (e : r.mask ⊆ T) :
    (∑ z, masked T (r.setting z) z) ≤ ∑ z, masked univ (r.setting z) z := by
  rw [r.reports (masked T),r.reports (masked univ)]
  apply sum_le_sum
  intro y _
  have c (i) (a : i ∉ T) := r.closed y (i := i) (fun b => a (e b))
  simpa only [union_eq_left.mpr (subset_univ T)] using enlarge (h.frame y) c univ

theorem Plan.Valid.fixed (h : r.Valid) {T : Mask} (e : T ⊆ r.mask) :
    (∑ z, masked T (r.setting z) z) = ∑ z, masked T r.initial z := by
  rw [r.reports (masked T),r.partition (masked T r.initial)]
  refine sum_congr rfl fun y _ => ?_
  have u (G : Site → Z → Bra) (a : ∀ i, r.early i = true → G i = r.initial i)
      (z) (b : z ∈ r.stage y) :
      probe (viewRay G z) T = probe (viewRay r.initial y) T := by
    apply congrArg D
    funext i
    by_cases t : i ∈ T
    · have q := (r.mem_mask i).mp (e t)
      have k : z i = y i := by
        simpa only [Plan.prefix,report,q,ite_true] using congrFun ((r.mem_stage _ _).mp b) i
      simp only [t,ite_true,viewRay,a i q,k]
    simp only [t,ite_false]
  have l (G : Site → Z → Bra) (a : ∀ i, r.early i = true → G i = r.initial i) :
      (∑ z ∈ r.stage y, masked T G z) =
        (∑ z ∈ r.stage y, prior G z) * |probe (viewRay r.initial y) T| := by
    rw [sum_mul]
    exact sum_congr rfl fun z b => by rw [masked,u G a z b]
  rw [l _ (h.keep y),l _ (fun _ _ => rfl),h.prior_preserved]

assert_kernel_only Plan.Valid.late
assert_kernel_only Plan.Valid.fixed

end
end TetraStereo.Clar.Affinity.Batch
