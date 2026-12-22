module

public import TetraStereo.Engine.RingRotorSplitExitCov

@[expose] public section

/-!
# The covariance of two exits is the variance of their intersection exit

Both clocks are fed by the same independent increments. Their cross moment
receives a contribution precisely while the walk is in both intervals. The
identity also applies when neither interval contains the other.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real

namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {K v L h D g R b : ℝ}

theorem still_live (L h : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    frozen L h x n ∈ Ico (h-L) h ↔ ∀ j ≤ n, walk x j ∈ Ico (h-L) h := by
  obtain ⟨k,hk,he,hu,hf⟩ := first x L h n
  rw [he]
  constructor
  · intro hl
    have hh := hf.resolve_right (not_not.mpr hl)
    intro j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl | hj'
    · exact hl
    · exact hu _ hj'
  · exact fun ha => ha k hk

theorem live_inter (hb : b = min h g) (hr : b-R = max (h-L) (g-D))
    (x : ℕ → ℝ) (n : ℕ) :
    live L h (frozen L h x n) * live D g (frozen D g x n) =
      live R b (frozen R b x n) ^ 2 := by
  have hiff : frozen R b x n ∈ Ico (b-R) b ↔
      frozen L h x n ∈ Ico (h-L) h ∧ frozen D g x n ∈ Ico (g-D) g := by
    rw [still_live,still_live,still_live]
    simp only [mem_Ico,hr,max_le_iff]
    simp only [hb,lt_min_iff]
    grind
  rcases live_cases L h (frozen L h x n) with ⟨hl,el⟩ | ⟨hl,el⟩ <;>
    rcases live_cases D g (frozen D g x n) with ⟨hd,ed⟩ | ⟨hd,ed⟩ <;>
    rcases live_cases R b (frozen R b x n) with ⟨hr',er⟩ | ⟨hr',er⟩ <;>
      simp [el,ed,er] <;> tauto

/-- The common-time identity, including the late-exit contribution. -/
theorem Clock.intersection (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L)
    (hg : g ∈ Icc (0:ℝ) D) (hb : b = min h g) (hr : b-R = max (h-L) (g-D))
    (n : ℕ) :
    (∫ ω, stopped X L h n ω * stopped X D g n ω ∂μ) =
      ∫ ω, (stopped X R b n ω)^2 ∂μ := by
  have hh' : b ∈ Icc (0:ℝ) R := by
    have : b-R ≤ 0 := by
      rw [hr]
      exact max_le (by linarith [hh.2]) (by linarith [hg.2])
    exact ⟨hb.symm ▸ le_min hh.1 hg.1,by linarith⟩
  induction n with
  | zero => simp [stopped,frozen]
  | succ n ih =>
    let s := stopped X L h n
    let u := stopped X R b n
    let t := stopped X D g n
    let a := fun ω => s ω * live D g (t ω) * X n ω
    let d := fun ω => t ω * live L h (s ω) * X n ω
    have hi := H.cross_int hh hg n n
    have hs := (bounded_integrable (stopped_measurable H.measurable R b n)
      (H.norm_bound hh' n)).2
    have hs' := (bounded_integrable (stopped_measurable H.measurable R b (n+1))
      (H.norm_bound hh' (n+1))).2
    obtain ⟨ha,hea⟩ := H.cross_zero hh D g (le_refl n)
    obtain ⟨hd',heb⟩ := H.cross_zero hg L h (le_refl n)
    have hm : Integrable (fun ω => s ω * t ω - (u ω)^2) μ := hi.sub hs
    obtain ⟨hhb,hehb⟩ := H.cross_zero hh' R b (le_refl n)
    have hd : Integrable (fun ω => a ω + d ω - 2 * (u ω * live R b (u ω) * X n ω)) μ :=
      (ha.add hd').sub (hhb.const_mul _)
    let e := fun ω => stopped X L h (n+1) ω * stopped X D g (n+1) ω -
      (stopped X R b (n+1) ω)^2
    have hineq : (∫ ω, e ω ∂μ) = ∫ ω, (s ω*t ω-(u ω)^2)+(a ω+d ω-2*(u ω * live R b (u ω) * X n ω)) ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      change (s ω + live L h (s ω)*X n ω)*(t ω + live D g (t ω)*X n ω) -
        (u ω + live R b (u ω)*X n ω)^2 =
        s ω*t ω-(u ω)^2+(a ω+d ω-2*(u ω * live R b (u ω) * X n ω))
      unfold a d
      have hprod : live L h (s ω) * live D g (t ω) = live R b (u ω)^2 :=
        live_inter hb hr (fun i => X i ω) n
      nlinarith only [congrArg (fun y => y*(X n ω)^2) hprod]
    have hab : Integrable (fun ω => a ω+d ω) μ := ha.add hd'
    unfold e at hineq
    rw [integral_sub (H.cross_int hh hg (n+1) (n+1)) hs',
      integral_add hm hd,integral_sub hi hs,integral_sub hab (hhb.const_mul _),
      integral_add ha hd',integral_const_mul,hea,heb,hehb] at hineq
    linarith only [hineq,ih]

theorem exit_poly (hh : h ∈ Icc (0:ℝ) L) (hk : 0 ≤ K)
    {y : ℝ} (hy : y ∈ Icc (h-L-K) (h+K)) :
    |y^2 + (L-2*h)*y - h*(L-h)| ≤ K*(L+K) + L^2 * live L h y := by
  have hl := hh.1.trans hh.2
  rw [show y^2 + (L-2*h)*y - h*(L-h) = (y-h)*(y-h+L) by ring]
  rcases live_cases L h y with ⟨⟨ha,hb⟩,e⟩ | ⟨hn,e⟩
  · rw [e,abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (by linarith : y-h ≤ 0) (by linarith : 0 ≤ y-h+L))]
    nlinarith only [mul_le_mul (by linarith : h-y ≤ L) (by linarith : y-h+L ≤ L)
      (by linarith : 0 ≤ y-h+L) hl,mul_nonneg hk (add_nonneg hl hk)]
  · rw [e,mul_zero,add_zero,abs_mul]
    by_cases ht : y < h
    · have hy' : y < h-L := lt_of_not_ge (fun he => hn ⟨he,ht⟩)
      rw [mul_comm K]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [hy.1],by linarith⟩)
        (abs_le.mpr ⟨by linarith [hy.1],by linarith⟩) (abs_nonneg _) (by positivity)
    · exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith [hy.2]⟩)
        (abs_le.mpr ⟨by linarith,by linarith [hy.2]⟩) (abs_nonneg _) hk

theorem Clock.square_error (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L)
    {n : ℕ} (hn : 0 < n) :
    |(∫ ω, (stopped X L h n ω)^2 ∂μ) - h*(L-h)| ≤
      K*(L+K) + L^2 * residual K v L n := by
  let s := stopped X L h n
  obtain ⟨hs,hs'⟩ := bounded_integrable (stopped_measurable H.measurable L h n)
    (H.norm_bound hh n)
  have hl := live_int (μ := μ) L h (stopped_measurable H.measurable L h n)
  have hm : Integrable (fun ω => (s ω)^2 + (L-2*h)*s ω) μ :=
    hs'.add (hs.const_mul _)
  have hi : Integrable (fun ω => (s ω)^2 + (L-2*h)*s ω - h*(L-h)) μ :=
    hm.sub (integrable_const _)
  have hu : Integrable (fun ω => K*(L+K) + L^2 * live L h (s ω)) μ :=
    (integrable_const _).add (hl.const_mul _)
  have he := (abs_integral_le_integral_abs (μ := μ)
      (f := fun ω => (s ω)^2 + (L-2*h)*s ω - h*(L-h))).trans
    (integral_mono_ae hi.abs hu (by
      filter_upwards [H.ae_bound] with ω hw
      exact exit_poly hh H.nonneg (frozen_bound hh H.nonneg hw n)))
  rw [integral_sub hm (integrable_const _),integral_add hs' (hs.const_mul _),
    integral_add (integrable_const _) (hl.const_mul _),integral_const_mul,integral_const_mul,
    H.stopped_mean hh n,integral_const,integral_const,probReal_univ,one_smul,
    one_smul,mul_zero,add_zero,integral_const_mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (H.late_le hh hn) (sq_nonneg _)))

assert_kernel_only Clock.intersection
assert_kernel_only Clock.square_error
end TetraStereo.Engine.RingSaddle.SplitExit
