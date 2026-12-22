module

public import TetraStereo.Engine.RingRotorSplitTimeExit
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-!
# Bounded independent increments stopped at an asymmetric interval

The walk freezes at its first exit. Measurability, independence of the next
step, and the first and second stopped moment identities are proved here.
Identical distributions are unnecessary. A common positive lower bound on
the second moments is enough.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real

namespace TetraStereo.Engine.RingSaddle.SplitExit

/-- A centered independent schedule with uniformly nondegenerate variance. -/
structure Clock {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (K v : ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  independent : iIndepFun X μ
  bounded : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ K
  centered : ∀ i, (∫ ω, X i ω ∂μ) = 0
  spread : ∀ i, v ≤ ∫ ω, (X i ω)^2 ∂μ
  nondegenerate : 0 < v
  nonneg : 0 ≤ K

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {L h K v : ℝ}

/-- The left boundary is included. Landing on it is not a lower exit. -/
def live (L h : ℝ) : ℝ → ℝ := (Ico (h-L) h).indicator 1

def frozen (L h : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => let y := frozen L h x n
           y + live L h y * x n

def stopped (X : ℕ → Ω → ℝ) (L h : ℝ) (n : ℕ) (ω : Ω) :=
  frozen L h (fun i => X i ω) n

omit [MeasurableSpace Ω] in
theorem step (n : ℕ) (ω : Ω) : stopped X L h (n+1) ω =
    stopped X L h n ω + live L h (stopped X L h n ω) * X n ω := rfl

theorem live_cases (L h y : ℝ) :
    (y ∈ Ico (h-L) h ∧ live L h y = 1) ∨
    (y ∉ Ico (h-L) h ∧ live L h y = 0) := by
  by_cases hy : y ∈ Ico (h-L) h
  · exact Or.inl ⟨hy, by simp [live, hy]⟩
  · exact Or.inr ⟨hy, by simp [live, hy]⟩

theorem live_measurable (L h : ℝ) : Measurable (live L h) :=
  (measurable_const (a := (1:ℝ))).indicator measurableSet_Ico

theorem stopped_measurable (hm : ∀ i, Measurable (X i)) (L h : ℝ) (n : ℕ) :
    Measurable (stopped X L h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (((live_measurable L h).comp ih).mul (hm n))

theorem frozen_congr {x y : ℕ → ℝ} (n : ℕ) (he : ∀ i < n, x i = y i) :
    frozen L h x n = frozen L h y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frozen, frozen, ih fun i hi => he i (by omega), he n (by omega)]

theorem Clock.indep (H : Clock μ X K v) (L h : ℝ) (n : ℕ) :
    IndepFun (stopped X L h n) (X n) μ := by
  let S := Finset.range n
  let T : Finset ℕ := {n}
  let Y (i : ℕ) (a : S → ℝ) := if hi : i ∈ S then a ⟨i,hi⟩ else 0
  have hm (i : ℕ) : Measurable (Y i) := by
    unfold Y
    by_cases hi : i ∈ S
    · simp only [dite_eq_left hi]; exact measurable_pi_apply _
    · simp only [dite_eq_right hi]; exact measurable_const
  have hd : Disjoint S T := by simp [S, T]
  have he := (H.independent.indepFun_finset S T hd H.measurable).comp
    (stopped_measurable hm L h n) (measurable_pi_apply (X := fun _ : T => ℝ) ⟨n, by simp [T]⟩)
  have hh : stopped Y L h n ∘ (fun ω (i : S) => X i ω) = stopped X L h n := by
    funext ω
    apply frozen_congr
    intro i hi
    simp [Y, show i ∈ S from Finset.mem_range.mpr hi]
  rw [hh] at he
  exact he

theorem Clock.ae_bound (H : Clock μ X K v) : ∀ᵐ ω ∂μ, ∀ i, |X i ω| ≤ K :=
  ae_all_iff.mpr H.bounded

theorem frozen_bound (hh : h ∈ Icc (0:ℝ) L) (hk : 0 ≤ K)
    {x : ℕ → ℝ} (hb : ∀ i, |x i| ≤ K) (n : ℕ) :
    frozen L h x n ∈ Icc (h-L-K) (h+K) := by
  induction n with
  | zero => simp only [frozen, mem_Icc]; constructor <;> linarith [hh.1, hh.2]
  | succ n ih =>
    rw [frozen]
    rcases live_cases L h (frozen L h x n) with ⟨⟨ha,hb'⟩,he⟩ | ⟨_,he⟩
    · simp only [he, one_mul, mem_Icc]
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hb n)
      constructor <;> linarith
    · simpa only [he, zero_mul, add_zero] using ih

theorem Clock.norm_bound (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n : ℕ) :
    ∀ᵐ ω ∂μ, |stopped X L h n ω| ≤ L+K := by
  filter_upwards [H.ae_bound] with ω hw
  have hs : stopped X L h n ω ∈ Icc (h-L-K) (h+K) := frozen_bound hh H.nonneg hw n
  exact abs_le.mpr ⟨by linarith [hh.1, hs.1], by linarith [hh.2, hs.2]⟩

variable [IsProbabilityMeasure μ]

theorem bounded_integrable {f : Ω → ℝ} {B : ℝ} (hm : Measurable f)
    (hb : ∀ᵐ ω ∂μ, |f ω| ≤ B) : Integrable f μ ∧ Integrable (fun ω => (f ω)^2) μ := by
  constructor
  · exact Integrable.of_bound hm.aestronglyMeasurable B (by simpa only [norm_eq_abs] using hb)
  · refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B^2) ?_
    filter_upwards [hb] with ω hω
    rw [norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _

theorem live_int (L h : ℝ) {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun ω => live L h (f ω)) μ := by
  refine Integrable.of_bound ((live_measurable L h).comp hf).aestronglyMeasurable 1 ?_
  apply Eventually.of_forall
  intro ω
  change ‖live L h (f ω)‖ ≤ 1
  rcases live_cases L h (f ω) with ⟨_,e⟩ | ⟨_,e⟩ <;> simp [e]

theorem Clock.stopped_mean (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n : ℕ) :
    (∫ ω, stopped X L h n ω ∂μ) = 0 := by
  induction n with
  | zero => simp [stopped, frozen]
  | succ n ih =>
    have hm := stopped_measurable H.measurable L h n
    have hi := (bounded_integrable hm (H.norm_bound hh n)).1
    have hj := (bounded_integrable (H.measurable n) (H.bounded n)).1
    have hin : IndepFun (fun ω => live L h (stopped X L h n ω)) (X n) μ :=
      (H.indep L h n).comp (live_measurable L h) measurable_id
    have hl := live_int (μ := μ) L h hm
    have hp : Integrable (fun ω => live L h (stopped X L h n ω) * X n ω) μ :=
      hin.integrable_mul hl hj
    simp_rw [step]
    rw [integral_add hi hp, ih, hin.integral_fun_mul_eq_mul_integral hl.1 hj.1, H.centered]
    ring

theorem Clock.square_step (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n : ℕ) :
    (∫ ω, (stopped X L h (n+1) ω)^2 ∂μ) =
      (∫ ω, (stopped X L h n ω)^2 ∂μ) +
        (∫ ω, live L h (stopped X L h n ω) ∂μ) * (∫ ω, (X n ω)^2 ∂μ) := by
  let s := stopped X L h n
  let a := fun y : ℝ => 2 * y * live L h y
  have hm := stopped_measurable H.measurable L h n
  have hi := (bounded_integrable hm (H.norm_bound hh n)).2
  obtain ⟨hj,hj'⟩ := bounded_integrable (H.measurable n) (H.bounded n)
  have hl := live_int (μ := μ) L h hm
  have ham : Measurable a := (measurable_const.mul measurable_id).mul (live_measurable L h)
  have ha : Integrable (fun ω => a (s ω)) μ := by
    refine Integrable.of_bound (ham.comp hm).aestronglyMeasurable (2*(L+K)) ?_
    filter_upwards [H.norm_bound hh n] with ω hw
    have hjj := (abs_nonneg _).trans hw
    change ‖2 * stopped X L h n ω * live L h (stopped X L h n ω)‖ ≤ _
    rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩ | ⟨_,e⟩ <;>
      simp only [e, mul_one, mul_zero, norm_eq_abs, abs_zero, abs_mul, abs_of_pos
        (by norm_num : (0:ℝ)<2)] <;> linarith
  have hind : IndepFun (fun ω => a (s ω)) (X n) μ :=
    (H.indep L h n).comp ham measurable_id
  have hind' : IndepFun (fun ω => live L h (s ω)) (fun ω => (X n ω)^2) μ :=
    (H.indep L h n).comp (live_measurable L h) (measurable_id.pow_const 2)
  have hp : Integrable (fun ω => a (s ω) * X n ω) μ := hind.integrable_mul ha hj
  have hq : Integrable (fun ω => live L h (s ω) * (X n ω)^2) μ :=
    hind'.integrable_mul hl hj'
  have e (ω : Ω) : (stopped X L h (n+1) ω)^2 =
      (s ω)^2 + a (s ω) * X n ω + live L h (s ω) * (X n ω)^2 := by
    rw [step]
    change (s ω + live L h (s ω) * X n ω)^2 = _
    unfold a
    rcases live_cases L h (s ω) with ⟨_,he⟩ | ⟨_,he⟩ <;> rw [he] <;> ring
  simp_rw [e]
  have hs : Integrable (fun ω => (s ω)^2 + a (s ω) * X n ω) μ := hi.add hp
  rw [integral_add hs hq, integral_add hi hp,
    hind.integral_fun_mul_eq_mul_integral ha.1 hj.1, H.centered,
    hind'.integral_fun_mul_eq_mul_integral hl.1 hj'.1, mul_zero, add_zero]

theorem Clock.late (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n : ℕ) :
    n * v * (∫ ω, live L h (stopped X L h n ω) ∂μ) ≤ (L+K)^2 := by
  have hm := stopped_measurable H.measurable L h
  have ht (k : ℕ) : k * v * (∫ ω, live L h (stopped X L h k ω) ∂μ) ≤
        ∫ ω, (stopped X L h k ω)^2 ∂μ := by
    induction k with
    | zero => simp [stopped, frozen]
    | succ k ih =>
      have h₀ : 0 ≤ ∫ ω, live L h (stopped X L h k ω) ∂μ := by
        apply integral_nonneg
        intro ω
        rcases live_cases L h (stopped X L h k ω) with ⟨_,e⟩ | ⟨_,e⟩ <;> simp [e]
      have hmono : (∫ ω, live L h (stopped X L h (k+1) ω) ∂μ) ≤
          ∫ ω, live L h (stopped X L h k ω) ∂μ := by
        refine integral_mono (live_int L h (hm _)) (live_int L h (hm _)) ?_
        intro ω
        dsimp
        rcases live_cases L h (stopped X L h k ω) with ⟨_,e⟩ | ⟨_,e⟩
        · rcases live_cases L h (stopped X L h (k+1) ω) with ⟨_,g⟩ | ⟨_,g⟩ <;> simp [e,g]
        · simp only [step,e,zero_mul,add_zero,le_refl]
      have hv := H.nondegenerate
      rw [H.square_step hh k]
      refine (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ ((k+1:ℕ):ℝ)*v)).trans ?_
      push_cast
      nlinarith only [ih, mul_le_mul_of_nonneg_left (H.spread k) h₀]
  refine (ht n).trans ?_
  have hv := (bounded_integrable (hm n) (H.norm_bound hh n)).2
  have hi : (∫ ω, (stopped X L h n ω)^2 ∂μ) ≤ ∫ _ : Ω, (L+K)^2 ∂μ := by
    refine integral_mono_ae hv (integrable_const _) ?_
    filter_upwards [H.norm_bound hh n] with ω hw
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  simpa using hi

assert_kernel_only Clock.indep
assert_kernel_only Clock.stopped_mean
assert_kernel_only Clock.square_step
assert_kernel_only Clock.late

end TetraStereo.Engine.RingSaddle.SplitExit
