module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchDomain

@[expose] public section

/-! # A strict uniform defect for the partial-prefix equations -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def defects (A : Mask) (u : Rays) :=
  ∑ T : Mask, if Ordered A T then |probe u T| else 0

theorem probe_cont (T : Mask) : Continuous (fun x : Box => probe (read x) T) := by
  let f (i : Site) (x : Box) := if i ∈ T then mark (read x i) else (1 : Mat)
  have h (i) : Continuous (f i) := by
    unfold f
    by_cases e : i ∈ T
    · simp only [e,ite_true]; exact mark_cont _
    simp only [e,ite_false]; exact continuous_const
  have c (i j) := half_cont.comp ((h i).mul (h j))
  have d := half_cont.comp ((h s₀).mul ((h s₁).mul ((h s₂).mul ((h s₃).mul ((h s₄).mul (h s₅))))))
  exact ((continuous_const.mul d).sub (((c s₀ s₁).mul (c s₂ s₃)).mul (c s₄ s₅))).sub
    (((c s₁ s₂).mul (c s₃ s₄)).mul (c s₅ s₀))

theorem defects_cont (A : Mask) : Continuous (fun x : Box => defects A (read x)) := by
  unfold defects
  apply continuous_finsetSum
  intro T _
  by_cases e : Ordered A T
  · simp only [e,ite_true]; exact (probe_cont T).abs
  simp only [e,ite_false]; exact continuous_const

theorem defects_pos (A : Mask) {u : Rays} (h : ∀ i, inner (u i) (u i) = 1) :
    0 < defects A u := by
  by_contra! e
  apply no_equal A u
  refine ⟨h,fun T a => ?_⟩
  have l : (if Ordered A T then |probe u T| else 0) ≤ defects A u :=
    single_le_sum (f := fun K => if Ordered A K then |probe u K| else 0)
      (fun K _ => by split <;> simp) (mem_univ T)
  rw [ite_eq_left a] at l
  exact abs_nonpos_iff.mp (l.trans e)

theorem minimum_mask (A : Mask) :
    ∃ d : ℝ, 0 < d ∧ ∀ u, (∀ i, inner (u i) (u i) = 1) → d ≤ defects A u := by
  obtain ⟨x,p,q⟩ := domain_compact.exists_isMinOn domain_live (defects_cont A).continuousOn
  refine ⟨defects A (read x),defects_pos A (u := read x) p,fun u t => ?_⟩
  have h : write u ∈ domain := by change ∀ i, inner _ _ = _; rw [read_write]; exact t
  have l : defects A (read x) ≤ defects A (read (write u)) := q h
  rwa [read_write] at l

theorem uniform_defect :
    ∃ d : ℝ, 0 < d ∧ ∀ A u, (∀ i, inner (u i) (u i) = 1) → d ≤ defects A u := by
  choose d p q using minimum_mask
  obtain ⟨A,_,a⟩ := exists_min_image univ d univ_nonempty
  exact ⟨d A,p A,fun B u t => (a B (mem_univ _)).trans (q B u t)⟩

assert_kernel_only uniform_defect

end
end TetraStereo.Clar.Affinity.Batch
