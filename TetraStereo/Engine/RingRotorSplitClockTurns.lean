module

public import TetraStereo.Engine.RingRotorSplitClockForecast
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Quadratic and quartic turn sums from a uniform restart

The decreasing list of turns of a centered motion has the distribution
of a uniform first fraction of the prescribed range followed by an
independent, equally rescaled copy. This one distributional identity
suffices to establish both convergences and all the moments used here.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
namespace TetraStereo.Engine.RingSaddle.Clock
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} {r : Ω → ℕ → ℝ} {C : ℝ}

def prepend (C : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => x n

def grow (C : ℝ) (r : Ω → ℕ → ℝ) (p : ℝ × Ω) (i : ℕ) :=
  p.1 * prepend C (r p.2) i

def part (k n : ℕ) (x : ℕ → ℝ) := ∑ i ∈ Finset.range n, (x i ^ 2)^k

def total (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (⨆ n, ENNReal.ofReal (part k n x)).toReal

def restartMeasure (μ : Measure Ω) := (volume.restrict (Ioc (0:ℝ) 1)).prod μ

def restartLaw (μ : Measure Ω) (C : ℝ) (r : Ω → ℕ → ℝ) :=
  μ.map r = (restartMeasure μ).map (grow C r)

structure Restart (μ : Measure Ω) (G : MeasurableSpace Ω) (C : ℝ) (r : Ω → ℕ → ℝ) :
    Prop where
  sub : G ≤ m
  meas : Measurable[G] r
  bound : ∀ᵐ ω ∂μ, ∀ i, r ω i ^ 2 ≤ C^2
  law : @restartLaw Ω m μ C r

theorem part_meas (k n : ℕ) : Measurable (part k n) := by unfold part; fun_prop

theorem total_meas (k : ℕ) : Measurable (total k) :=
  (Measurable.iSup (fun i => (part_meas k i).ennreal_ofReal)).ennreal_toReal

theorem part_pos (k n : ℕ) (x : ℕ → ℝ) : 0 ≤ part k n x :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg (sq_nonneg _) _)

theorem part_mono (k : ℕ) (x : ℕ → ℝ) : Monotone (fun n => part k n x) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [part, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (pow_nonneg (sq_nonneg _) _)

omit m in
theorem part_grow (C : ℝ) (r : Ω → ℕ → ℝ) (p : ℝ × Ω) (k n : ℕ) :
    part k (n+1) (grow C r p) = p.1^(2*k) * ((C^2)^k + part k n (r p.2)) := by
  simp only [part,Finset.sum_range_succ',grow,prepend,mul_pow,← pow_mul,
    mul_add,Finset.mul_sum]
  ring

namespace Restart
variable [IsProbabilityMeasure μ] (h : Restart μ G C r)

omit [IsProbabilityMeasure μ] in
include h in
theorem orig : Measurable r := h.meas.mono h.sub le_rfl

omit [IsProbabilityMeasure μ] in
include h in
theorem image : Measurable (grow C r) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | zero => exact measurable_fst.mul measurable_const
  | succ i => exact measurable_fst.mul ((measurable_pi_apply i).comp (h.orig.comp measurable_snd))

omit [IsProbabilityMeasure μ] in
include h in
theorem transfer (F : (ℕ → ℝ) → ℝ) (hm : Measurable F) :
    (∫ ω, F (r ω) ∂μ) = ∫ p, F (grow C r p) ∂restartMeasure μ := by
  have he := h.law
  unfold restartLaw at he
  rw [← integral_map h.orig.aemeasurable hm.aestronglyMeasurable, he,
    integral_map h.image.aemeasurable hm.aestronglyMeasurable]

include h in
theorem partial_L2 (k n : ℕ) : MemLp (fun ω => part k n (r ω)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    ((part_meas k n).comp h.orig).aestronglyMeasurable).mpr
  refine Integrable.of_bound (((part_meas k n).comp h.orig).pow_const 2).aestronglyMeasurable
    (((n:ℝ)*(C^2)^k)^2) ?_
  filter_upwards [h.bound] with ω hb
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (part_pos _ _ _)
  exact (Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
      pow_le_pow_left₀ (sq_nonneg _) (hb i) k)).trans (by simp)

include h in
theorem step (k n : ℕ) :
    (∫ ω, part k (n+1) (r ω) ∂μ) =
      (1 / (((2*k:ℕ):ℝ)+1)) * ((C^2)^k + ∫ ω, part k n (r ω) ∂μ) := by
  have hi := (h.partial_L2 k n).integrable (by norm_num)
  rw [h.transfer _ (part_meas k (n+1))]
  simp only [part_grow,restartMeasure]
  rw [integral_prod_mul (fun x : ℝ => x^(2*k)) (fun ω => (C^2)^k + part k n (r ω)),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_pow,
    integral_add (integrable_const _) hi,integral_const]
  simp

include h in
theorem second_step (n : ℕ) :
    (∫ ω, part 1 (n+1) (r ω)^2 ∂μ) = (1/5) * (C^4 +
    2*C^2*(∫ ω, part 1 n (r ω) ∂μ) + (∫ ω, part 1 n (r ω)^2 ∂μ)) := by
  have hi := (h.partial_L2 1 n).integrable (by norm_num)
  have hc : Integrable (fun ω => C^4 + 2*C^2*part 1 n (r ω)) μ :=
    (integrable_const _).add (hi.const_mul _)
  have he (p : ℝ × Ω) : part 1 (n+1) (grow C r p)^2 =
      p.1^4*(C^4 + 2*C^2*part 1 n (r p.2) + part 1 n (r p.2)^2) := by
    rw [part_grow]
    ring
  rw [h.transfer _ ((part_meas 1 (n+1)).pow_const 2)]
  simp only [he,restartMeasure]
  rw [integral_prod_mul (fun x : ℝ => x^4)
      (fun ω => C^4 + 2*C^2*part 1 n (r ω) + part 1 n (r ω)^2),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_pow,
    integral_add hc (h.partial_L2 1 n).integrable_sq,
    integral_add (integrable_const _) (hi.const_mul _),integral_const,integral_const_mul]
  norm_num

include h in
theorem bound_partial (k n : ℕ) (hk : k = 1 ∨ k = 2) :
    (∫ ω, part k n (r ω) ∂μ) ≤ (C^2)^k := by
  induction n with
  | zero => simpa [part] using pow_nonneg (sq_nonneg C) k
  | succ n ih =>
    rw [h.step]
    have hn := pow_nonneg (sq_nonneg C) k
    rcases hk with rfl | rfl <;> norm_num at * <;> linarith

include h in
theorem bound_second (n : ℕ) : (∫ ω, part 1 n (r ω)^2 ∂μ) ≤ C^4 := by
  induction n with
  | zero => simp [part]; positivity
  | succ n ih =>
    rw [h.second_step]
    have he := mul_le_mul_of_nonneg_left (h.bound_partial 1 n (Or.inl rfl)) (sq_nonneg C)
    norm_num at he
    linarith [show 0 ≤ C^4 by positivity]


include h in
theorem sums {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∀ᵐ ω ∂μ, HasSum (fun i => (r ω i ^ 2)^k) (total k (r ω)) := by
  let f := fun n ω => ENNReal.ofReal (part k n (r ω))
  have hm (n : ℕ) : Measurable (f n) := ((part_meas k n).comp h.orig).ennreal_ofReal
  have ho (ω : Ω) : Monotone (fun n => f n ω) :=
    fun _ _ hij => ENNReal.ofReal_le_ofReal (part_mono k (r ω) hij)
  have hd : (∫⁻ ω, ⨆ n, f n ω ∂μ) ≤ ENNReal.ofReal ((C^2)^k) := by
    rw [lintegral_iSup hm (fun _ _ hij ω => ho ω hij)]
    refine iSup_le fun n => ?_
    have hi := (h.partial_L2 k n).integrable (by norm_num)
    rw [show (∫⁻ ω, f n ω ∂μ) = ENNReal.ofReal (∫ ω, part k n (r ω) ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => part_pos _ _ _)).symm]
    exact ENNReal.ofReal_le_ofReal (h.bound_partial k n hk)
  have hn := ae_lt_top' (Measurable.iSup hm).aemeasurable (lt_of_le_of_lt hd
    ENNReal.ofReal_lt_top).ne
  filter_upwards [hn] with ω hω
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => pow_nonneg (sq_nonneg _) k) _).mpr
  have hl := (ENNReal.tendsto_toReal hω.ne).comp (tendsto_atTop_iSup (ho ω))
  apply hl.congr'
  exact Eventually.of_forall (fun n => ENNReal.toReal_ofReal (part_pos k n (r ω)))

include h in
theorem partial_lim {k : ℕ} (hk : k = 1 ∨ k = 2) :
    Tendsto (fun n => ∫ ω, part k n (r ω) ∂μ) atTop (𝓝 ((C^2)^k / ((2*k:ℕ):ℝ))) := by
  let f := fun n => ∫ ω, part k n (r ω) ∂μ
  have hi (n : ℕ) : Integrable (fun ω => part k n (r ω)) μ :=
    (h.partial_L2 k n).integrable (by norm_num)
  have hm : Monotone f := fun i j hij => integral_mono (hi i) (hi j)
    (fun ω => part_mono k (r ω) hij)
  have hl := tendsto_atTop_ciSup hm ⟨(C^2)^k, forall_mem_range.mpr (fun n => h.bound_partial k n hk)⟩
  have he : (⨆ n, f n) = (1/(((2*k:ℕ):ℝ)+1))*((C^2)^k + (⨆ n, f n)) := by
    refine tendsto_nhds_unique (hl.comp (tendsto_add_atTop_nat 1)) ?_
    apply ((hl.const_add ((C^2)^k)).const_mul _).congr'
    exact Eventually.of_forall fun n => (h.step k n).symm
  have eq : (⨆ n, f n) = (C^2)^k / ((2*k:ℕ):ℝ) := by
    rcases hk with rfl | rfl <;> norm_num at he ⊢ <;> linarith
  rw [← eq]
  exact hl

include h in
theorem second_lim :
    Tendsto (fun n => ∫ ω, part 1 n (r ω)^2 ∂μ) atTop (𝓝 (C^4/2)) := by
  let f := fun n => ∫ ω, part 1 n (r ω)^2 ∂μ
  have hm : Monotone f := fun i j hij => integral_mono (h.partial_L2 1 i).integrable_sq
    (h.partial_L2 1 j).integrable_sq (fun ω => pow_le_pow_left₀ (part_pos _ _ _)
      (part_mono 1 (r ω) hij) 2)
  have hl := tendsto_atTop_ciSup hm ⟨C^4, forall_mem_range.mpr h.bound_second⟩
  have hv := h.partial_lim (Or.inl rfl)
  have he := ((((hv.const_mul (2*C^2)).const_add (C^4)).add hl).const_mul (1/5))
  have hs := tendsto_nhds_unique (hl.comp (tendsto_add_atTop_nat 1))
    (he.congr' (Eventually.of_forall fun n => (h.second_step n).symm))
  have eq : (⨆ n, f n) = C^4/2 := by norm_num at hs; linarith
  rw [← eq]
  exact hl

omit [IsProbabilityMeasure μ] in
private theorem recover {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {b : ℝ}
    (hm : Measurable f) (hi : ∀ n, Integrable (F n) μ) (hp : ∀ n ω, 0 ≤ F n ω)
    (ho : ∀ ω, Monotone fun n => F n ω)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (he : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 b)) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = b := by
  have hn : ∀ᵐ ω ∂μ, 0 ≤ f ω := ht.mono fun ω hω =>
    ge_of_tendsto' hω (fun n => hp n ω)
  have hint := integrable_limit hm.aemeasurable hn hi hp ht he
  refine ⟨hint,tendsto_nhds_unique ?_ he⟩
  refine tendsto_integral_of_dominated_convergence f (fun n => (hi n).1) hint ?_ ht
  intro n
  filter_upwards [ht] with ω hω
  rw [Real.norm_of_nonneg (hp n ω)]
  exact ge_of_tendsto hω ((eventually_ge_atTop n).mono fun _ hle => ho ω hle)

include h in
theorem moment {k : ℕ} (hk : k = 1 ∨ k = 2) :
    Integrable (fun ω => total k (r ω)) μ ∧
    (∫ ω, total k (r ω) ∂μ) = (C^2)^k / ((2*k:ℕ):ℝ) :=
  recover (F := fun n ω => part k n (r ω)) ((total_meas k).comp h.orig)
    (fun n => (h.partial_L2 k n).integrable (by norm_num)) (fun _ _ => part_pos _ _ _)
    (fun ω => part_mono k (r ω)) ((h.sums hk).mono fun _ hh => hh.tendsto_sum_nat)
    (h.partial_lim hk)

include h in
theorem quad_second :
    MemLp (fun ω => total 1 (r ω)) 2 μ ∧ (∫ ω, total 1 (r ω)^2 ∂μ) = C^4/2 := by
  have hm : Measurable (fun ω => total 1 (r ω)) := (total_meas 1).comp h.orig
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  exact recover (F := fun n ω => part 1 n (r ω)^2) (hm.pow_const 2)
    (fun n => (h.partial_L2 1 n).integrable_sq) (fun _ _ => sq_nonneg _)
    (fun ω _ _ hle => pow_le_pow_left₀ (part_pos _ _ _) (part_mono 1 (r ω) hle) 2)
    ((h.sums (Or.inl rfl)).mono fun _ hh => hh.tendsto_sum_nat.pow 2) h.second_lim

end Restart

assert_kernel_only Restart.sums
assert_kernel_only Restart.moment
assert_kernel_only Restart.quad_second
end TetraStereo.Engine.RingSaddle.Clock
end
