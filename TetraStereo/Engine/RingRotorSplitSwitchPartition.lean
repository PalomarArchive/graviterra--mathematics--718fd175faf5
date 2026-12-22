module

public import TetraStereo.Engine.RingRotorSplitSwitchAtoms
public import TetraStereo.Engine.RingRotorSplitPoissonMeshBound

@[expose] public section

/-! # Equality on every finite observation of a range grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

variable {r : ℕ → ℝ} {n : ℕ}

def gridWord (n : ℕ) (w : Fin (n+1) → Bool) (i : ℕ) : ℝ :=
  if hi : i ≤ n then if w ⟨i,by omega⟩ then 1 else -1 else -1

theorem gridWord_cases (n : ℕ) (w : Fin (n+1) → Bool) (i : ℕ) :
    gridWord n w i = -1 ∨ gridWord n w i = 1 := by
  unfold gridWord
  split_ifs <;> simp

omit m in
theorem gridWord_fiber (B : ℝ → Ω → ℝ) (r : ℕ → ℝ) (n : ℕ) (w : Fin (n+1) → Bool)
    (ω : Ω) : ω ∈ readings B r (gridWord n w) n ↔
    (fun i : Fin (n+1) => decide (orientation B (r i.val) ω = 1)) = w := by
  constructor
  · intro h
    funext i
    have ht : i.val ≤ n := by omega
    simp only [h i.val ht, gridWord, dite_eq_left ht]
    cases hw : w i <;> norm_num
  · intro h i hi
    rw [gridWord,dite_eq_left hi,← h]
    rcases two_signs B (r i) ω with hh|hh <;> norm_num [hh]

theorem Process.grid_meas (P : Process μ ℱ B) (k : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    Measurable (gridEstimate B k r n) := by
  apply Measurable.const_mul
  apply Finset.measurable_fun_prod
  intro i _
  exact Measurable.ite (measurableSet_eq_fun
    ((P.observed _).mono (P.history_sub _) le_rfl)
    ((P.observed _).mono (P.history_sub _) le_rfl)) measurable_const measurable_const

omit m in
theorem grid_bound (hr : StrictMono r) (h0 : 0 < r 0) (hk : 0 < k) (B : ℝ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ‖gridEstimate B k r n ω‖ ≤ 1 := by
  have hv := GridWeight.weight_mem (n := n) hk h0 (fun i _ => hr (Nat.lt_succ_self i))
    (fun i => orientation B (r i) ω)
  have ha : 0 < initialWeight k (r 0) := by unfold initialWeight; positivity
  have hb : initialWeight k (r 0) ≤ 1 :=
    (div_le_one (by positivity : 0 < 1+cosh (k*r 0))).mpr (by linarith [one_le_cosh (k*r 0)])
  exact (Real.norm_of_nonneg (mul_pos ha hv.1).le).trans_le ((mul_le_of_le_one_left hv.1.le hb).trans hv.2)

variable [IsProbabilityMeasure μ]

theorem Process.grid_integral (P : Process μ ℱ B) (hr : StrictMono r)
    (h0 : 0 < r 0) (hk : 0 < k) (n : ℕ) (hE : MeasurableSet E)
    (hs : ∀ ω ∈ E, ∀ v, (∀ i ≤ n, orientation B (r i) v = orientation B (r i) ω) → v ∈ E) :
    (∫ ω in E, discount B k (r n) ω ∂μ) = ∫ ω in E, gridEstimate B k r n ω ∂μ := by
  let A := fun w : Fin (n+1) → Bool => E ∩ readings B r (gridWord n w) n
  have hA : ∀ w, MeasurableSet (A w) :=
    fun w => hE.inter (P.history_sub _ _ (P.readings_known hr _ _))
  have he : (⋃ w, A w) = E := by
    ext ω
    simp [A,gridWord_fiber]
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hu hv => hij
      (((gridWord_fiber _ _ _ _ _).mp hu.2).symm.trans ((gridWord_fiber _ _ _ _ _).mp hv.2))
  have hI : Integrable (gridEstimate B k r n) μ :=
    Integrable.of_bound (P.grid_meas k r n).aestronglyMeasurable 1
      (Eventually.of_forall (grid_bound hr h0 hk B n))
  rw [← he,integral_iUnion_fintype hA hd (fun _ => (P.discount_int _ _).integrableOn),
    integral_iUnion_fintype hA hd (fun _ => hI.integrableOn)]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : (A w).Nonempty
  · obtain ⟨ω,hω⟩ := h
    have hh : A w = readings B r (gridWord n w) n := by
      apply inter_eq_self_of_subset_right
      intro v hv
      exact hs ω hω.1 v fun i hi => (hv i hi).trans (hω.2 i hi).symm
    have hx : EqOn (gridEstimate B k r n)
        (fun _ => initialWeight k (r 0) * GridWeight.weight k r (gridWord n w) n) (A w) := by
      intro v hv
      unfold gridEstimate GridWeight.weight
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hm := Finset.mem_range.mp hi
      simp only [hv.2 i hm.le,hv.2 (i+1) hm]
    rw [setIntegral_congr_fun (hA w) hx,hh,P.readings_law hr h0 hk _ (gridWord_cases _ _),
      setIntegral_const,smul_eq_mul]
  · simp [not_nonempty_iff_eq_empty.mp h]

assert_kernel_only Process.grid_integral
end TetraStereo.Engine.RingSaddle.Wiener
