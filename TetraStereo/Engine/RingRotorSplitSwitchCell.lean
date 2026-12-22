module

public import TetraStereo.Engine.RingRotorSplitSwitchKernel
public import TetraStereo.Engine.RingRotorSplitSwitchBrownian
public import TetraStereo.Engine.RingRotorSplitPoissonMeshRatio

@[expose] public section

/-! # Exact sign cell probabilities under the discounted law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

omit m in
theorem two_signs (B : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    orientation B x ω = -1 ∨ orientation B x ω = 1 := by
  rcases Extrema.mark_cases (track B ω) x with h|h <;> norm_num [orientation,h]

omit m in
theorem upper_sign (B : ℝ → Ω → ℝ) (c : ℝ) :
    {ω | orientation B c ω = 1} = finishUp B c := by
  ext ω
  simp only [finishUp,orientation,mem_ofPred_eq]
  constructor <;> intro h <;> linarith

omit m in
theorem lower_sign (B : ℝ → Ω → ℝ) (c : ℝ) :
    {ω | orientation B c ω = -1} = (finishUp B c)ᶜ := by
  rw [← upper_sign]
  ext ω
  rcases two_signs B c ω with h|h <;> norm_num [h]

variable [IsProbabilityMeasure μ] {y z a : ℝ}

theorem Process.start_cell (P : Process μ ℱ B) (hc : 0 < c) (hk : 0 < k)
    (hy : y = -1 ∨ y = 1) :
    (∫ ω in {ω | orientation B c ω = y}, discount B k c ω ∂μ) =
    μ.real {ω | orientation B c ω = y} * (2/(1+cosh (k*c))) := by
  obtain ⟨ha,hb⟩ := P.split_transform hc hk
  rw [← integral_add_compl (P.up_meas c) (P.discount_int c k)] at hb
  rw [P.fair_endpoint hc hy]
  rcases hy with rfl|rfl
  · rw [lower_sign]; linarith
  · rw [upper_sign]; linarith

theorem Process.discount_step (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (hk : 0 < k) (he : MeasurableSet[P.history c] E)
    (hy : y = -1 ∨ y = 1) (hz : z = -1 ∨ z = 1)
    (hx : ∀ ω ∈ E, orientation B c ω = y) :
    (∫ ω in E ∩ {ω | orientation B d ω = z}, discount B k d ω ∂μ) =
      ((cosh (k*c/2) / cosh (k*d/2))^2 +
        y*z*(sinh (k*c/2) / sinh (k*d/2))^2)/2 *
        (∫ ω in E, discount B k c ω ∂μ) := by
  obtain ⟨ha,hb⟩ := P.discount_kernel hc hd.le hk he
  have ht : upMass μ B E k c + downMass μ B E k c = ∫ ω in E, discount B k c ω ∂μ := by
    unfold upMass downMass
    rw [integral_indicator (P.up_meas _), integral_indicator (P.up_meas _).compl]
    exact integral_add_compl (P.up_meas _) (P.discount_int _ _).integrableOn
  have hu : upMass μ B E k c - downMass μ B E k c = y * (∫ ω in E, discount B k c ω ∂μ) := by
    rw [← ht]
    rcases hy with rfl|rfl
    · have hs : E ∩ finishUp B c = ∅ := by
        rw [← upper_sign]
        exact eq_empty_of_forall_notMem fun ω h => by
          have hu : orientation B c ω = 1 := h.2
          linarith [hx ω h.1]
      rw [upMass,setIntegral_indicator (P.up_meas _),hs,setIntegral_empty]
      ring
    · have hs : E ∩ (finishUp B c)ᶜ = ∅ := by
        rw [← upper_sign]
        exact eq_empty_of_forall_notMem fun ω h => h.2 (hx ω h.1)
      rw [downMass,setIntegral_indicator (P.up_meas _).compl,hs,setIntegral_empty]
      ring
  rw [ht] at ha
  rw [hu] at hb
  unfold upMass downMass at ha hb
  rw [setIntegral_indicator (P.up_meas _),setIntegral_indicator (P.up_meas _).compl] at ha hb
  rcases hz with rfl|rfl
  · rw [lower_sign]; linarith only [ha,hb]
  · rw [upper_sign]; linarith only [ha,hb]

theorem Process.plain_step (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (he : MeasurableSet[P.history c] E) (hy : y = -1 ∨ y = 1) (hz : z = -1 ∨ z = 1)
    (hx : ∀ ω ∈ E, orientation B c ω = y) :
    μ.real (E ∩ {ω | orientation B d ω = z}) = μ.real E * ((1+y*z*(c/d)^2)/2) := by
  by_cases h : y = z
  · subst z
    have ha : E ∩ {ω | orientation B d ω = y} =
        E ∩ (Switch.change (orientation B) c d)ᶜ := by
      ext ω
      apply and_congr_right
      intro hw
      simp [Switch.change,hx ω hw,eq_comm]
    rw [ha,P.sign_chain.same hc hd.le he,Switch.flip]
    rcases hy with rfl|rfl <;> ring
  · have ha : E ∩ {ω | orientation B d ω = z} = E ∩ Switch.change (orientation B) c d := by
      ext ω
      apply and_congr_right
      intro hw
      simp only [Switch.change,mem_ofPred_eq,hx ω hw]
      rcases two_signs B d ω with hω|hω <;> rcases hy with rfl|rfl <;>
        rcases hz with rfl|rfl <;> first | contradiction | norm_num [hω]
    rw [ha,P.sign_chain.parity _ _ hc hd.le _ he,Switch.flip]
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> first | contradiction | ring

assert_kernel_only Process.discount_step
end TetraStereo.Engine.RingSaddle.Wiener
