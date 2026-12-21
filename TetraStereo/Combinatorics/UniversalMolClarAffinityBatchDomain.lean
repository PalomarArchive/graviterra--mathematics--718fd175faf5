module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchNoEqual

@[expose] public section

/-! # Compact coordinates for the six chosen output directions -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

abbrev Box := Site → Tri → ℝ

def read (x : Box) (i : Site) : Dir := ⟨x i 0,x i 1,x i 2⟩
def write (u : Rays) : Box := fun i => ![(u i).x,(u i).y,(u i).z]
def domain : Set Box := {x | ∀ i, inner (read x i) (read x i) = 1}

theorem read_write (u : Rays) : read (write u) = u := rfl

theorem domain_live : domain.Nonempty :=
  ⟨write (fun _ => vx),fun _ => by rw [read_write]; norm_num [inner,vx]⟩

theorem domain_closed : IsClosed domain := by
  unfold domain
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ continuous_const
  simp only [read,inner]
  fun_prop

theorem domain_bound {x : Box} (h : x ∈ domain) (i : Site) (j : Tri) : |x i j| ≤ 1 := by
  have e := h i
  simp only [read,inner] at e
  have u : x i j ^ 2 ≤ 1 := by
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]
    all_goals linarith only [e,sq_nonneg (x i 0),sq_nonneg (x i 1),sq_nonneg (x i 2)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i j+1)],by nlinarith [sq_nonneg (x i j-1)]⟩

theorem domain_compact : IsCompact domain := by
  let lo : Box := fun _ _ => -1
  let hi : Box := fun _ _ => 1
  apply (isCompact_Icc (a := lo) (b := hi)).of_isClosed_subset domain_closed
  intro x h
  exact ⟨fun i j => (abs_le.mp (domain_bound h i j)).1,fun i j =>
    (abs_le.mp (domain_bound h i j)).2⟩

theorem mark_cont (i : Site) : Continuous (fun x : Box => mark (read x i)) := by
  apply continuous_const.add
  apply continuous_matrix
  intro a b
  cases a <;> cases b <;> simp [read,S] <;> fun_prop

theorem half_cont : Continuous half := by
  unfold half
  exact (Complex.continuous_re.comp (continuous_id (X := Mat)).matrix_trace).div_const _

assert_kernel_only domain_compact
assert_kernel_only mark_cont

end
end TetraStereo.Clar.Affinity.Batch
