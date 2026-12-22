module

public import TetraStereo.Engine.RingRotorSplitClockRates
public import TetraStereo.Engine.RingRotorSplitClockTurns

@[expose] public section

/-!
# Predicting the recording times from the switch ranges

Inputs: the uniform restart law, reflection of the endpoint, and the
conditional Laplace transforms of completion and first attainment, written
as exponential-mode products. No first or second moments are postulated.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
namespace TetraStereo.Engine.RingSaddle.Clock

def rates (B : ℝ) {Ω : Type*} (r : Ω → ℕ → ℝ) (ω : Ω) := modes (prepend B (r ω))

def quadratic {Ω : Type*} (r : Ω → ℕ → ℝ) (ω : Ω) := total 1 (r ω)
def quartic {Ω : Type*} (r : Ω → ℕ → ℝ) (ω : Ω) := total 2 (r ω)

def spread {Ω : Type*} (B : ℝ) (r : Ω → ℕ → ℝ) (ω : Ω) :=
  (2/45) * (B^4 + quartic r ω)

theorem prepend_sum {x : ℕ → ℝ} {k : ℕ} {z : ℝ} (B : ℝ)
    (h : HasSum (fun n => x n ^ k) z) :
    HasSum (fun n => prepend B x n ^ k) (B^k+z) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [prepend] using h

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} {r : Ω → ℕ → ℝ} {C B : ℝ} {T U : Ω → ℝ}
  {A : Set Ω} [IsProbabilityMeasure μ]

namespace Restart
variable (h : Restart μ G C r)

include h in
theorem mean2 : (∫ ω, quadratic r ω ∂μ) = C^2/2 := by
  simpa [quadratic] using (h.moment (Or.inl rfl)).2

include h in
theorem mean4 : (∫ ω, quartic r ω ∂μ) = C^4/4 := by
  simpa [quartic,← pow_mul] using (h.moment (Or.inr rfl)).2

include h in
theorem data (B : ℝ) :
    Modes μ (rates B r) (Predict.cert B (quadratic r)) (spread B r) := by
  refine ⟨Eventually.of_forall fun _ => modes_pos _,?_,?_,?_,?_⟩
  · filter_upwards [h.sums (Or.inl rfl)] with ω hu
    simp only [pow_one] at hu
    exact modes_sum (prepend_sum B hu)
  · filter_upwards [h.sums (Or.inr rfl)] with ω hu
    simp only [← pow_mul,show 2*2 = 4 by rfl] at hu
    exact modes_sq (prepend_sum B hu)
  · exact ((memLp_const (B^2)).add h.quad_second.1).const_mul (1/3 : ℝ)
  · exact ((integrable_const (B^4)).add (h.moment (Or.inr rfl)).1).const_mul (2/45 : ℝ)

include h in
theorem forecast (ht : Transform μ G T (rates B r)) :
    Predict.Forecast μ G T (Predict.cert B (quadratic r)) :=
  ht.forecast (h.data B) (stronglyMeasurable_const.mul
    (stronglyMeasurable_const.add (((total_meas 1).comp h.meas).stronglyMeasurable)))

include h in
theorem time_mean (ht : Transform μ G T (rates B r)) :
    (∫ ω, T ω ∂μ) = (B^2+C^2/2)/3 := by
  have hi : Integrable (quadratic r) μ := (h.moment (Or.inl rfl)).1
  rw [(h.forecast ht).same_mean]
  unfold Predict.cert
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const,h.mean2]
  simp
  ring

include h in
theorem time_second (ht : Transform μ G T (rates B r)) :
    (∫ ω, T ω^2 ∂μ) = (B^4+B^2*C^2+C^4/2)/9 + (2/45)*(B^4+C^4/4) := by
  have hi : Integrable (quadratic r) μ := (h.moment (Or.inl rfl)).1
  have hj : Integrable (quartic r) μ := (h.moment (Or.inr rfl)).1
  have hk : Integrable (fun ω => quadratic r ω^2) μ := h.quad_second.1.integrable_sq
  have he : (∫ ω, quadratic r ω^2 ∂μ) = C^4/2 := h.quad_second.2
  have hm : Integrable (fun ω => B^4 + (2*B^2)*quadratic r ω) μ :=
    (integrable_const _).add (hi.const_mul _)
  have hv (ω : Ω) : Predict.cert B (quadratic r) ω ^ 2 =
      (B^4 + (2*B^2)*quadratic r ω + quadratic r ω^2) / 9 := by
    unfold Predict.cert
    ring
  rw [ht.second (h.data B)]
  simp only [hv,spread]
  rw [integral_div,integral_add hm hk,integral_add (integrable_const _) (hi.const_mul _),
    integral_const,integral_const_mul,he,h.mean2,integral_const_mul,
    integral_add (integrable_const _) hj,integral_const,h.mean4]
  simp
  ring

end Restart


def bit {Ω : Type*} (A : Set Ω) := A.indicator (fun _ => (1:ℝ))
def chooseTime {Ω : Type*} (A : Set Ω) (T U : Ω → ℝ) :=
  A.indicator T + Aᶜ.indicator U

variable {σ : Ω ≃ᵐ Ω}

omit [IsProbabilityMeasure μ] in
theorem reflect_half (ha : MeasurableSet A) (hσ : MeasurePreserving σ μ μ)
    (hf : ∀ᵐ ω ∂μ, σ ω ∈ A ↔ ω ∉ A) {Y : Ω → ℝ} (hy : Integrable Y μ)
    (hi : ∀ᵐ ω ∂μ, Y (σ ω) = Y ω) :
    (∫ ω, bit A ω * Y ω ∂μ) = (∫ ω, Y ω ∂μ) / 2 := by
  have hj : Integrable (fun ω => bit A ω * Y ω) μ := by
    convert hy.indicator ha using 1
    ext ω
    by_cases hx : ω ∈ A <;> simp [bit,hx]
  have he : (∫ ω, Y ω ∂μ) =
      (∫ ω, bit A ω * Y ω ∂μ) + (∫ ω, bit A ω * Y ω ∂μ) := by
    have hk : Integrable (fun ω => bit A (σ ω) * Y (σ ω)) μ :=
      hσ.integrable_comp_of_integrable hj
    calc
      _ = ∫ ω, bit A ω * Y ω + bit A (σ ω) * Y (σ ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf,hi] with ω hw hn
        by_cases hx : ω ∈ A <;> simp [bit,hw,hn,hx]
      _ = _ := by rw [integral_add hj hk,hσ.integral_comp' (fun ω => bit A ω * Y ω)]
  linarith

theorem turns (h : Restart μ G C r) (hc : 0 < C)
    (ha : MeasurableSet[G] A) (hσ : MeasurePreserving σ μ μ)
    (hf : ∀ᵐ ω ∂μ, σ ω ∈ A ↔ ω ∉ A) (hr : ∀ᵐ ω ∂μ, r (σ ω) = r ω) :
    Predict.TurnMoments μ C (quadratic r) (bit A) := by
  have hm := h.sub A ha
  refine ⟨hc,h.quad_second.1,(memLp_const _).indicator hm.nullMeasurableSet,
    h.mean2,h.quad_second.2,?_,?_,?_⟩
  · simpa using reflect_half hm hσ hf (integrable_const (1:ℝ))
      (Eventually.of_forall fun _ => rfl)
  · filter_upwards with ω
    by_cases hx : ω ∈ A <;> simp [bit,hx]
  · have hi : Integrable (quadratic r) μ := (h.moment (Or.inl rfl)).1
    rw [reflect_half hm hσ hf hi (hr.mono fun _ hω => congrArg (total 1) hω),h.mean2]
    ring

omit [IsProbabilityMeasure μ] in
theorem choose_second (ha : MeasurableSet A) (hσ : MeasurePreserving σ μ μ)
    (hf : ∀ᵐ ω ∂μ, σ ω ∈ A ↔ ω ∉ A)
    (ht : MemLp T 2 μ) (hu : MemLp U 2 μ)
    (ht' : ∀ᵐ ω ∂μ, T (σ ω) = T ω) (hu' : ∀ᵐ ω ∂μ, U (σ ω) = U ω) :
    (∫ ω, chooseTime A T U ω ^ 2 ∂μ) =
      ((∫ ω, T ω^2 ∂μ) + (∫ ω, U ω^2 ∂μ))/2 := by
  let Y := fun ω => T ω ^ 2 - U ω ^ 2
  have hy : Integrable Y μ := ht.integrable_sq.sub hu.integrable_sq
  have hi : ∀ᵐ ω ∂μ, Y (σ ω) = Y ω := by
    filter_upwards [ht',hu'] with ω h₁ h₂
    simp [Y,h₁,h₂]
  have he (ω : Ω) : chooseTime A T U ω ^ 2 = A.indicator Y ω + U ω ^ 2 := by
    by_cases hx : ω ∈ A <;> simp [Y,chooseTime,hx]
  have hw : A.indicator Y = fun ω => bit A ω * Y ω := by
    ext ω
    by_cases hx : ω ∈ A <;> simp [bit,hx]
  simp only [he]
  rw [integral_add (hy.indicator ha) hu.integrable_sq,hw,reflect_half ha hσ hf hy hi]
  unfold Y
  rw [integral_sub ht.integrable_sq hu.integrable_sq]
  ring


/-- The limiting squared-error gains follow without assuming any of the
moment identities. The terminal sign chooses the maximum time. Zero in
the second transform appends only modes of zero weight. -/
theorem prediction (hc : 0 < C) (h : Restart μ G C r)
    (ht : Transform μ G T (rates C r)) (hu : Transform μ G U (rates 0 r))
    (ha : MeasurableSet[G] A) (hσ : MeasurePreserving σ μ μ)
    (hf : ∀ᵐ ω ∂μ, σ ω ∈ A ↔ ω ∉ A) (hr : ∀ᵐ ω ∂μ, r (σ ω) = r ω)
    (ht' : ∀ᵐ ω ∂μ, T (σ ω) = T ω) (hu' : ∀ᵐ ω ∂μ, U (σ ω) = U ω) :
    let Q := quadratic r
    let X := chooseTime A T U
    let L := Predict.launch C Q (bit A)
    Predict.Forecast μ G T (Predict.cert C Q) ∧
    Predict.Forecast μ G U (Predict.early Q) ∧ Predict.Forecast μ G X L ∧
    (∫ ω, T ω ^ 2 ∂μ) = C^4/3 ∧
    (∫ ω, U ω ^ 2 ∂μ) = C^4/15 ∧ (∫ ω, X ω ^ 2 ∂μ) = C^4/5 ∧
    Predict.gain μ T (Predict.cert C Q) = 1/3 ∧
    Predict.gain μ U (Predict.early Q) = 5/7 ∧ Predict.gain μ X L = 5/8 := by
  have ft := h.forecast ht
  have fu : Predict.Forecast μ G U (Predict.early (quadratic r)) := by
    have he : Predict.cert 0 (quadratic r) = Predict.early (quadratic r) := by
      ext ω
      simp [Predict.cert,Predict.early]
    rw [← he]
    exact h.forecast hu
  have fx := Predict.select ha ft fu
  have t₂ : (∫ ω, T ω^2 ∂μ) = C^4/3 := by rw [h.time_second ht]; ring
  have u₂ : (∫ ω, U ω^2 ∂μ) = C^4/15 := by rw [h.time_second hu]; ring
  have x₂ : (∫ ω, chooseTime A T U ω^2 ∂μ) = C^4/5 := by
    rw [choose_second (h.sub A ha) hσ hf ft.target fu.target ht' hu', t₂,u₂]
    ring
  exact ⟨ft,fu,fx,t₂,u₂,x₂,
    Predict.fractions (turns h hc ha hσ hf hr) ft fu fx t₂ u₂ x₂⟩

assert_kernel_only Restart.time_mean
assert_kernel_only Restart.time_second
assert_kernel_only prediction
end TetraStereo.Engine.RingSaddle.Clock
end
