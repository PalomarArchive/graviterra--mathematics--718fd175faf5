module

public import TetraStereo.Engine.RingRotorSplitExitRate

@[expose] public section

/-!
# Covariance bound for stopped sums on one shared schedule

The thresholds and prefix lengths may differ. Simultaneous live increments
contribute at most the second moment of the first stopped sum. No nesting or
restart at a random level is needed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {L h D g K v : ℝ} {n m : ℕ}

theorem Clock.indep_pair (H : Clock μ X K v) (L h D g : ℝ) (hmn : m ≤ n) :
    IndepFun (fun ω => (stopped X L h m ω, stopped X D g n ω)) (X n) μ := by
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
    ((stopped_measurable hm L h m).prodMk (stopped_measurable hm D g n))
    (measurable_pi_apply (X := fun _ : T => ℝ) ⟨n, by simp [T]⟩)
  have hh : (fun u => (stopped Y L h m u, stopped Y D g n u)) ∘
      (fun ω (i : S) => X i ω) =
      (fun ω => (stopped X L h m ω, stopped X D g n ω)) := by
    funext ω
    apply Prod.ext <;> apply frozen_congr <;> intro i hi <;>
      simp [Y, show i ∈ S from Finset.mem_range.mpr (by omega)]
  rw [hh] at he
  exact he

variable [IsProbabilityMeasure μ]

theorem Clock.cross_zero (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L)
    (D g : ℝ) (hmn : m ≤ n) :
    let f := fun ω => stopped X L h m ω * live D g (stopped X D g n ω) * X n ω
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = 0 := by
  let a := fun ω => stopped X L h m ω * live D g (stopped X D g n ω)
  have hi : IndepFun a (X n) μ :=
    (H.indep_pair L h D g hmn).comp
      (measurable_fst.mul ((live_measurable D g).comp measurable_snd)) measurable_id
  have hma : Measurable a := (stopped_measurable H.measurable L h m).mul
    ((live_measurable D g).comp (stopped_measurable H.measurable D g n))
  have ha : Integrable a μ := by
    refine Integrable.of_bound hma.aestronglyMeasurable (L+K) ?_
    filter_upwards [H.norm_bound hh m] with ω hw
    have hp := (abs_nonneg _).trans hw
    unfold a
    rcases live_cases D g (stopped X D g n ω) with ⟨_,e⟩ | ⟨_,e⟩ <;>
      simp only [e,mul_one,mul_zero,norm_eq_abs,abs_zero] <;> assumption
  have hx := (bounded_integrable (H.measurable n) (H.bounded n)).1
  refine ⟨hi.integrable_mul ha hx,?_⟩
  exact (hi.integral_fun_mul_eq_mul_integral ha.1 hx.1).trans (by rw [H.centered, mul_zero])

theorem Clock.cross_int (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L)
    (hg : g ∈ Icc (0:ℝ) D) (m n : ℕ) :
    Integrable (fun ω => stopped X L h m ω * stopped X D g n ω) μ := by
  refine Integrable.of_bound ((stopped_measurable H.measurable L h m).mul
    (stopped_measurable H.measurable D g n)).aestronglyMeasurable ((L+K)*(D+K)) ?_
  filter_upwards [H.norm_bound hh m,H.norm_bound hg n] with ω hu hw
  rw [norm_eq_abs,abs_mul]
  exact mul_le_mul hu hw (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem Clock.cross_same (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L)
    (hg : g ∈ Icc (0:ℝ) D) (n : ℕ) :
    (∫ ω, stopped X L h n ω * stopped X D g n ω ∂μ) ≤
      ∫ ω, (stopped X L h n ω)^2 ∂μ := by
  induction n with
  | zero => simp [stopped,frozen]
  | succ n ih =>
    let s := stopped X L h n
    let t := stopped X D g n
    let a := fun ω => s ω * live D g (t ω) * X n ω
    let b := fun ω => t ω * live L h (s ω) * X n ω
    have hi := H.cross_int hh hg n n
    have hs := (bounded_integrable (stopped_measurable H.measurable L h n)
      (H.norm_bound hh n)).2
    have hs' := (bounded_integrable (stopped_measurable H.measurable L h (n+1))
      (H.norm_bound hh (n+1))).2
    obtain ⟨ha,hea⟩ := H.cross_zero hh D g (le_refl n)
    obtain ⟨hb,heb⟩ := H.cross_zero hg L h (le_refl n)
    have hm : Integrable (fun ω => s ω * t ω - (s ω)^2) μ := hi.sub hs
    obtain ⟨hhb,hehb⟩ := H.cross_zero hh L h (le_refl n)
    have hd : Integrable (fun ω => a ω + b ω - 2 * (s ω * live L h (s ω) * X n ω)) μ :=
      (ha.add hb).sub (hhb.const_mul _)
    let e := fun ω => stopped X L h (n+1) ω * stopped X D g (n+1) ω -
      (stopped X L h (n+1) ω)^2
    have hf : Integrable e μ := (H.cross_int hh hg (n+1) (n+1)).sub hs'
    have hineq : (∫ ω, e ω ∂μ) ≤ ∫ ω, (s ω*t ω-(s ω)^2)+(a ω+b ω-2*(s ω * live L h (s ω) * X n ω)) ∂μ := by
      refine integral_mono hf (hm.add hd) ?_
      intro ω
      change (s ω + live L h (s ω)*X n ω)*(t ω + live D g (t ω)*X n ω) -
        (s ω + live L h (s ω)*X n ω)^2 ≤
        s ω*t ω-(s ω)^2+(a ω+b ω-2*(s ω * live L h (s ω) * X n ω))
      unfold a b
      rcases live_cases L h (s ω) with ⟨_,u⟩ | ⟨_,u⟩ <;>
        rcases live_cases D g (t ω) with ⟨_,w⟩ | ⟨_,w⟩ <;>
          rw [u,w] <;> nlinarith only [sq_nonneg (X n ω)]
    have hab : Integrable (fun ω => a ω+b ω) μ := ha.add hb
    unfold e at hineq
    rw [integral_sub (H.cross_int hh hg (n+1) (n+1)) hs',
      integral_add hm hd,integral_sub hi hs,integral_sub hab (hhb.const_mul _),
      integral_add ha hb,integral_const_mul,hea,heb,hehb] at hineq
    linarith only [hineq,ih]

theorem Clock.cross (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L)
    (hg : g ∈ Icc (0:ℝ) D) (hmn : m ≤ n) :
    (∫ ω, stopped X L h m ω * stopped X D g n ω ∂μ) ≤ (L+K)^2 := by
  induction n,hmn using Nat.le_induction with
  | base =>
    refine (H.cross_same hh hg m).trans ?_
    have hs := (bounded_integrable (stopped_measurable H.measurable L h m)
      (H.norm_bound hh m)).2
    have hw : (∫ ω, (stopped X L h m ω)^2 ∂μ) ≤ ∫ _ : Ω, (L+K)^2 ∂μ := by
      refine integral_mono_ae hs (integrable_const _) ?_
      filter_upwards [H.norm_bound hh m] with ω hu
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
    simpa using hw
  | succ n hmn ih =>
    obtain ⟨ha,hea⟩ := H.cross_zero hh D g hmn
    simp_rw [show ∀ ω, stopped X L h m ω * stopped X D g (n+1) ω =
        stopped X L h m ω * stopped X D g n ω +
        stopped X L h m ω * live D g (stopped X D g n ω) * X n ω by
          intro ω; rw [step (X:=X) (L:=D) (h:=g) n]; ring]
    rw [integral_add (H.cross_int hh hg m n) ha, hea, add_zero]
    exact ih

assert_kernel_only Clock.cross
end TetraStereo.Engine.RingSaddle.SplitExit
