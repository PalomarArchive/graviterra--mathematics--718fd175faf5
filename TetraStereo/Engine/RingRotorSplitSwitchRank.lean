module

public import TetraStereo.Engine.RingRotorSplitSwitchForecast

@[expose] public section

/-! # How finite retention changes prediction of all three Brownian times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

open Clock Predict ProbabilityTheory
variable [IsProbabilityMeasure μ] {C : ℝ}

theorem Process.rank_risk (P : Process μ ℱ B) (hc : 0 < C) (n : ℕ)
    {T H J : Ω → ℝ} (hf : Forecast μ (switchData B C) T H)
    (he : ∀ ω, H ω - J ω = Turns.residual C n (ranges B C ω) / 3) :
    risk μ T J = variance T μ - variance H μ + C^4/(36*5^n) := by
  have hr := P.data_restart hc
  have hi := hr.retention n
  have hj : J = H - (fun ω => (quadratic (ranges B C) ω - Turns.estimate C n (ranges B C ω)) / 3) := by
    ext ω
    have ht := he ω
    simp only [Turns.residual] at ht
    simp only [Pi.sub_apply,quadratic]
    linarith
  have hm : StronglyMeasurable[switchData B C] J := by
    rw [hj]
    exact hf.seen.sub ((((Turns.residual_meas C n).comp hr.meas).div_const 3).stronglyMeasurable)
  have hJ : MemLp J 2 μ := by
    rw [hj]
    simp_rw [div_eq_mul_inv]
    exact hf.pred.sub ((hi.target.sub hi.pred).mul_const _)
  have hp : risk μ H J = C^4/(36*5^n) := by
    unfold risk
    simp only [he,div_pow]
    rw [integral_div,hr.loss]
    ring
  rw [hf.pythagoras hm hJ,hp]
  linarith [hf.variance_split]


theorem Process.rank_gain (P : Process μ ℱ B) (hc : 0 < C) (n : ℕ) :
    let q := Turns.estimate C n ∘ ranges B C
    gain μ (time B C) (cert C q) = (1 - 1/5^n)/3 ∧
    gain μ (earlier B C) (early q) = (5/7)*(1 - 1/5^n) ∧
    gain μ (maximumTime B C) (launch C q (bit (endingHigh B C))) = 5/8 - 5/(16*5^n) := by
  intro q
  obtain ⟨ht,hu,hx,ht₂,hu₂,hx₂,_⟩ := P.switch_forecasts hc
  have h := P.turn_moments hc
  have vt : variance (time B C) μ = C^4/12 := by
    rw [raw_variance ht.target,ht₂,ht.same_mean,h.cert_mean]
    ring
  have vu : variance (earlier B C) μ = 7*C^4/180 := by
    rw [raw_variance hu.target,hu₂,hu.same_mean,h.early_mean]
    ring
  have vx : variance (maximumTime B C) μ = 4*C^4/45 := by
    rw [raw_variance hx.target,hx₂,hx.same_mean,h.launch_mean]
    ring
  have rt := P.rank_risk hc n ht (J := cert C q) (fun ω => by
    simp only [cert,quadratic,q,Function.comp_apply,Turns.residual]; ring)
  have ru := P.rank_risk hc n hu (J := early q) (fun ω => by
    simp only [early,quadratic,q,Function.comp_apply,Turns.residual]; ring)
  have rx := P.rank_risk hc n hx (J := launch C q (bit (endingHigh B C))) (fun ω => by
    simp only [launch,quadratic,q,Function.comp_apply,Turns.residual]; ring)
  unfold gain
  rw [rt,ru,rx,vt,vu,vx,h.cert_var,h.early_var,h.launch_var]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

assert_kernel_only Process.rank_gain
end TetraStereo.Engine.RingSaddle.Wiener
