module

public import TetraStereo.Engine.RingRotorSplitPoissonUniform

@[expose] public section

/-!
# Conditional Poisson increments determine all finite-dimensional distributions

The count N c d is a measurable version at each fixed pair c < d.
Additivity is required only almost surely for each fixed triple.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Clock.Turns

variable {Ω : Type*} [m : MeasurableSpace Ω]

structure Process (μ : Measure Ω) (H : ℝ → MeasurableSpace Ω)
    (N : ℝ → ℝ → Ω → ℕ) : Prop where
  sub : ∀ c, 0 < c → H c ≤ m
  mono : ∀ {c d}, 0 < c → c ≤ d → H c ≤ H d
  meas : ∀ {c d}, 0 < c → c < d → Measurable[H d] (N c d)
  sum : ∀ {a c d}, 0 < a → a < c → c < d →
    ∀ᵐ ω ∂μ, N a d ω = N a c ω + N c d ω
  increment : ∀ {c d}, 0 < c → c < d → ∀ (E : Set Ω), MeasurableSet[H c] E →
    ∀ k : ℕ, μ.real (E ∩ {ω | N c d ω = k}) =
      μ.real E * (Real.exp (-Real.log (d/c)) * Real.log (d/c)^k / k.factorial)

variable {μ : Measure Ω} {H : ℝ → MeasurableSpace Ω} {N : ℝ → ℝ → Ω → ℕ}
  {ι : Type*} [LinearOrder ι] {e : ι → ℝ} {s : Finset ι} {i : ι} {C : ℝ}
  {k n : ℕ}

def report (e : ι → ℝ) (f : ι → ℕ) (s : Finset ι) (C : ℝ) (k : ℕ) : Set Path :=
  {x | ∀ a ∈ s, count 1 (e a / C) x + k = f a}

omit [LinearOrder ι] in
theorem report_meas (e : ι → ℝ) (f : ι → ℕ) (s : Finset ι) (C : ℝ) (k : ℕ) :
    MeasurableSet (report e f s C k) := by
  simp only [report,ofPred_forall]
  exact MeasurableSet.biInter (Finset.countable_toSet s) fun a _ =>
    (count_meas 1 (e a/C)) (show MeasurableSet {j | j + k = f a} from .of_discrete)

theorem report_step (f : ι → ℕ) (hi : 0 < e i) (hi' : e i < C)
    (hs : ∀ a ∈ s, 0 < e a ∧ e a < e i) (hn : n+k = f i) :
    iid.real (product 1 ⁻¹' report e f (insert i s) C k) =
      mass (e i/C) n * iid.real (product 1 ⁻¹' report e f s (e i) (f i)) := by
  have ht := div_pos hi (hi.trans hi')
  rw [← (product_restart 1).count_joint one_pos ht
    ((div_le_one (hi.trans hi')).mpr hi'.le) n (report_meas e f s (e i) (f i))]
  apply measureReal_congr
  filter_upwards [(product_restart 1).valid one_pos] with w hw
  simp only [report,mem_ofPred_eq,Finset.forall_mem_insert,← hn,
    Nat.add_left_inj]
  apply and_congr_right
  intro he
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have hm := hw.count_mul one_pos ht (div_pos (hs a ha).1 hi)
    ((div_le_one hi).mpr (hs a ha).2.le)
  rw [show (e i / C) * (e a / e i) = e a / C by field_simp, he] at hm
  rw [hm]
  omega

namespace Process

theorem sample_step (h : Process μ H N) (f : ι → ℕ) (hi : 0 < e i) (hi' : e i < C)
    (hs : ∀ a ∈ s, 0 < e a ∧ e a < e i) (hn : n+k = f i) :
    μ.real {ω | ∀ a ∈ insert i s, N (e a) C ω + k = f a} =
      mass (e i/C) n * μ.real {ω | ∀ a ∈ s, N (e a) (e i) ω + f i = f a} := by
  have hp : MeasurableSet[H (e i)] {ω | ∀ a ∈ s, N (e a) (e i) ω + f i = f a} := by
    simp only [ofPred_forall]
    exact MeasurableSet.biInter (Finset.countable_toSet s) fun a ha =>
      (h.meas (hs a ha).1 (hs a ha).2)
        (show MeasurableSet {j | j + f i = f a} from .of_discrete)
  have hm : ∀ᵐ ω ∂μ, ∀ a ∈ s, N (e a) C ω = N (e a) (e i) ω + N (e i) C ω :=
    (ae_ball_iff (Finset.countable_toSet s)).mpr fun a ha =>
      h.sum (hs a ha).1 (hs a ha).2 hi'
  have hr := h.increment hi hi' _ hp n
  rw [Real.exp_neg, Real.exp_log (div_pos (hi.trans hi') hi),inv_div] at hr
  rw [mul_comm,mass,one_div,inv_div,← hr]
  apply measureReal_congr
  filter_upwards [hm] with ω hω
  simp only [Finset.forall_mem_insert,← hn,Nat.add_left_inj]
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [and_comm]
  apply and_congr_left
  intro he
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  rw [hω a ha,he,add_assoc]

/-- Every finite family of tail counts has the same law as in the
uniform product model. The offset k enables induction by the largest level. -/
theorem finite_law [IsProbabilityMeasure μ] (h : Process μ H N) (he : StrictMono e)
    (f : ι → ℕ) (s : Finset ι) (C : ℝ) (k : ℕ) (hs : ∀ a ∈ s, 0 < e a ∧ e a < C) :
    μ.real {ω | ∀ a ∈ s, N (e a) C ω + k = f a} =
      iid.real (product 1 ⁻¹' report e f s C k) := by
  induction s using Finset.induction_on_max generalizing C k with
  | empty => simp [report]
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hs
    obtain ⟨⟨hi0,hic⟩,hs'⟩ := hs
    have hs'' : ∀ a ∈ s, 0 < e a ∧ e a < e i := fun a ha => ⟨(hs' a ha).1,he (hi a ha)⟩
    by_cases hk : k ≤ f i
    · have hn := Nat.sub_add_cancel hk
      rw [h.sample_step f hi0 hic hs'' hn,report_step f hi0 hic hs'' hn,ih _ _ hs'']
    · have hx (a : ℕ) : a+k ≠ f i := by omega
      simp [report,hx]

end Process

assert_kernel_only report_meas
assert_kernel_only report_step
assert_kernel_only Process.sample_step
assert_kernel_only Process.finite_law
end TetraStereo.Engine.RingSaddle.Clock.Turns
end
