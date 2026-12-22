module

public import TetraStereo.Engine.RingRotorSplitSwitchGrid

@[expose] public section

/-!
# Geometric meshes and observable turn counts

Taking a limit of sampled counts gives a version measurable by the terminal
level. On paths with finitely many locally isolated turns the sampled count
eventually agrees with the pathwise count.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Switch
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {H : ℝ → MeasurableSpace Ω} {Y : ℝ → Ω → ℝ} {c d t : ℝ} {E : Set Ω}

def grid (c t : ℝ) (n i : ℕ) := c * exp (i * (t/n))

theorem grid_zero (c t : ℝ) (n : ℕ) : grid c t n 0 = c := by simp [grid]

theorem grid_last (hn : 0 < n) (c t : ℝ) : grid c t n n = c * exp t := by
  rw [grid,mul_div_cancel₀ _ (by positivity)]

theorem grid_step (c t : ℝ) (n i : ℕ) :
    grid c t n (i+1) = grid c t n i * exp (t/n) := by
  simp only [grid,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_assoc]

theorem grid_incr (hc : 0 < c) (ht : 0 < t) (hn : 0 < n) :
    StrictMono (grid c t n) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [grid_step]
  exact lt_mul_of_one_lt_right (by unfold grid; positivity) (one_lt_exp_iff.mpr (by positivity))

theorem grid_flip (hc : 0 < c) (t : ℝ) (n i : ℕ) :
    flip (grid c t n i) (grid c t n (i+1)) = rare t n := by
  have hp : 0 < grid c t n i := by unfold grid; positivity
  rw [flip,grid_step,← div_div,div_self hp.ne',one_div,← Real.exp_neg,
    ← Real.exp_natCast_mul,rare]
  push_cast
  ring_nf

theorem grid_fine (hc : 0 < c) (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < n, grid c t n (i+1) - grid c t n i < ε := by
  have h0 : Tendsto (fun n : ℕ => t/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => Real.exp (t/(n:ℝ))) atTop (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp h0
  have hl := (he.sub_const 1).const_mul (c * Real.exp t)
  rw [exp_zero,sub_self,mul_zero] at hl
  filter_upwards [eventually_gt_atTop 0,hl.eventually (gt_mem_nhds hε)] with n hn hn'
  intro i hi
  rw [grid_step]
  calc
    _ = grid c t n i * (exp (t/n) - 1) := by ring
    _ ≤ grid c t n n * (exp (t/n) - 1) :=
      mul_le_mul_of_nonneg_right ((grid_incr hc ht hn).monotone hi.le)
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    _ < ε := by rw [grid_last hn]; exact hn'

def level (Y : ℝ → Ω → ℝ) (c d : ℝ) (n : ℕ) :=
  sampled Y (grid c (log (d/c)) (n+1)) (n+1)

theorem grid_end (hc : 0 < c) (hd : c < d) (n : ℕ) :
    grid c (log (d/c)) (n+1) (n+1) = d := by
  rw [grid_last (Nat.succ_pos _),exp_log (div_pos (hc.trans hd) hc),mul_div_cancel₀ _ hc.ne']

theorem Chain.level_meas (h : Chain μ H Y) (hc : 0 < c) (hd : c < d) (n : ℕ) :
    Measurable[H d] (level Y c d n) := by
  have ht := log_pos ((one_lt_div hc).mpr hd)
  have hm := h.sampled_meas (grid_incr hc ht (Nat.succ_pos n)).monotone
    (by rw [grid_zero]; exact hc) (n+1)
  rw [grid_end hc hd] at hm
  exact hm

def count (Y : ℝ → Ω → ℝ) (c d : ℝ) (ω : Ω) :=
  liminf (fun n => level Y c d n ω) atTop

omit m in
theorem count_stable {ω : Ω} {k : ℕ} (he : ∀ᶠ n in atTop, level Y c d n ω = k) :
    count Y c d ω = k := by
  have h : (fun n => level Y c d n ω) =ᶠ[atTop] fun _ => k := he
  exact (liminf_congr h).trans (liminf_const k)

theorem Chain.count_meas (h : Chain μ H Y) (hc : 0 < c) (hd : c < d) :
    Measurable[H d] (count Y c d) :=
  Measurable.liminf (h.level_meas hc hd)

variable [IsFiniteMeasure μ]

theorem mass_limit {g : ℕ → Ω → ℕ} {f : Ω → ℕ} (hg : ∀ n, Measurable (g n))
    (hf : Measurable f) (hs : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, g n ω = f ω)
    (hE : MeasurableSet E) (k : ℕ) :
    Tendsto (fun n => μ.real (E ∩ {ω | g n ω = k})) atTop
      (𝓝 (μ.real (E ∩ {ω | f ω = k}))) := by
  have hm (n : ℕ) : MeasurableSet (E ∩ {ω | g n ω = k}) :=
    hE.inter ((hg n) (measurableSet_singleton k))
  have hn : MeasurableSet (E ∩ {ω | f ω = k}) :=
    hE.inter (hf (measurableSet_singleton k))
  simp_rw [← integral_indicator_one (hm _),← integral_indicator_one hn]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (measurable_one.indicator (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun ω => by
      simp only [Set.indicator]
      split <;> simp
  · filter_upwards [hs] with ω hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    by_cases hv : ω ∈ E ∩ {ω | f ω = k}
    · exact (Set.indicator_of_mem hv _).trans (Set.indicator_of_mem (show ω ∈ E ∩ {ω | g n ω = k} from ⟨hv.1,hn.trans hv.2⟩) _).symm
    · have hw : ω ∉ E ∩ {ω | g n ω = k} := fun ht => hv ⟨ht.1,hn.symm.trans ht.2⟩
      rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem hw]

theorem Chain.poisson (h : Chain μ H Y) (hc : 0 < c) (hd : c < d)
    (hs : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, level Y c d n ω = count Y c d ω)
    (hE : MeasurableSet[H c] E) (k : ℕ) :
    μ.real (E ∩ {ω | count Y c d ω = k}) = μ.real E * mass (log (d/c)) k := by
  have hm := h.sub d (hc.trans hd)
  have hl := mass_limit (fun n => (h.level_meas hc hd n).mono hm le_rfl)
    ((h.count_meas hc hd).mono hm le_rfl) hs (h.sub c hc _ hE) k
  apply tendsto_nhds_unique hl
  have ht := log_pos ((one_lt_div hc).mpr hd)
  refine (((bin_limit (log (d/c)) k).comp (tendsto_add_atTop_nat 1)).const_mul
    (μ.real E)).congr' (Eventually.of_forall fun n => ?_)
  exact (h.histogram (grid_incr hc ht (Nat.succ_pos n)).monotone
    (by rw [grid_zero]; exact hc) (by rw [grid_zero]; exact hE)
    (rare_lt _ _) (grid_flip hc _ _) (n+1) k).symm

assert_kernel_only grid_fine
assert_kernel_only Chain.poisson
end TetraStereo.Engine.RingSaddle.Switch
