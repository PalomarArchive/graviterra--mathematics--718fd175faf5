module

public import TetraStereo.Engine.RingRotorSplitSwitchWeighted

@[expose] public section

/-! # Discounted masses restricted to an event -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

def upMass (μ : Measure Ω) (B : ℝ → Ω → ℝ) (E : Set Ω) (k c : ℝ) :=
  ∫ ω in E, (finishUp B c).indicator (discount B k c) ω ∂μ

def downMass (μ : Measure Ω) (B : ℝ → Ω → ℝ) (E : Set Ω) (k c : ℝ) :=
  ∫ ω in E, (finishUp B c)ᶜ.indicator (discount B k c) ω ∂μ

variable [IsProbabilityMeasure μ]

theorem Process.paired_mass (P : Process μ ℱ B) (hc : 0 < c) (E : Set Ω) (k : ℝ) :
    (∫ ω in E, pairedWeight B k c ω ∂μ) =
      upMass μ B E k c + exp (-(k*c)) * downMass μ B E k c := by
  have hi := (P.discount_int c k).integrableOn (s := E)
  have hm := P.up_meas c
  rw [integral_congr_ae (ae_restrict_of_ae (P.path.mono fun _ hw => paired_value hc hw k)),
    integral_add (hi.indicator hm) ((hi.indicator hm.compl).const_mul _), integral_const_mul]
  rfl

theorem Process.paired_upMass (P : Process μ ℱ B) (hc : 0 < c) (E : Set Ω) (k : ℝ) :
    (∫ ω in E, pairedWeight B k c ω * Extrema.mark (track B ω) c ∂μ) =
      upMass μ B E k c := by
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [P.path] with ω hw
  rw [paired_value hc hw k]
  rcases Extrema.mark_cases (track B ω) c with hm|hm <;>
    simp [hm,finishUp,indicator]

omit m in
theorem discount_neg (B : ℝ → Ω → ℝ) (k c : ℝ) : discount B (-k) c = discount B k c := by
  funext ω
  simp [discount]

omit [IsProbabilityMeasure μ] in
theorem upMass_neg (μ : Measure Ω) (B : ℝ → Ω → ℝ) (E : Set Ω) (k : ℝ) :
    upMass μ B E (-k) = upMass μ B E k := by
  funext x
  simp [upMass,discount_neg]

omit [IsProbabilityMeasure μ] in
theorem downMass_neg (μ : Measure Ω) (B : ℝ → Ω → ℝ) (E : Set Ω) (k : ℝ) :
    downMass μ B E (-k) = downMass μ B E k := by
  funext x
  simp [downMass,discount_neg]

assert_kernel_only Process.paired_upMass
end TetraStereo.Engine.RingSaddle.Wiener
