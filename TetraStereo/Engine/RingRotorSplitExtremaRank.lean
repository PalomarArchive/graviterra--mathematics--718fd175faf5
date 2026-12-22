module

public import TetraStereo.Engine.RingRotorSplitSwitchRank

@[expose] public section

/-!
# Retaining the terminal bit with the first n turn levels
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock Predict

variable {Ω : Type*} {B : ℝ → Ω → ℝ} {C : ℝ}

def rankView (B : ℝ → Ω → ℝ) (C : ℝ) (n : ℕ) (ω : Ω) :=
  (orientation B C ω, Turns.keep n (ranges B C ω))

@[instance_reducible] def rankData (B : ℝ → Ω → ℝ) (C : ℝ) (n : ℕ) :=
  MeasurableSpace.comap (rankView B C n) inferInstance

theorem rank_sub (B : ℝ → Ω → ℝ) (C : ℝ) (n : ℕ) : rankData B C n ≤ switchData B C := by
  let := switchData B C
  have hm : Measurable (fun ω => (orientation B C ω,ranges B C ω)) := comap_measurable _
  exact (hm.fst.prodMk ((Turns.keep_meas n).comp hm.snd)).comap_le

theorem rank_meas (B : ℝ → Ω → ℝ) (C : ℝ) (n : ℕ) :
    Measurable[rankData B C n] (Turns.estimate C n ∘ ranges B C) ∧
      Measurable[rankData B C n] (bit (endingHigh B C)) := by
  let := rankData B C n
  have hm : Measurable (rankView B C n) := comap_measurable _
  have hb : MeasurableSet (endingHigh B C) := measurableSet_eq_fun hm.fst measurable_const
  refine ⟨?_,measurable_const.indicator hb⟩
  have he : Turns.estimate C n ∘ ranges B C =
      Turns.estimate C n ∘ (fun ω => (rankView B C n ω).2) :=
    funext fun _ => (Turns.estimate_keep C n _).symm
  rw [he]
  exact (Turns.estimate_meas C n).comp hm.snd

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  [IsProbabilityMeasure μ]

/-- Integrability on one terminal side transfers to the other by equality
of restricted range laws. -/
private theorem halves_zero (P : Process μ ℱ B) (hc : 0 < C)
    (F : Turns.Path → ℝ) (hm : Measurable F)
    (hi : IntegrableOn (F ∘ ranges B C) (endingHigh B C) μ ∨
      IntegrableOn (F ∘ ranges B C) (endingHigh B C)ᶜ μ)
    (hz : (∫ ω, F (ranges B C ω) ∂μ) = 0) :
    (∫ ω in endingHigh B C, F (ranges B C ω) ∂μ) = 0 ∧
      (∫ ω in (endingHigh B C)ᶜ, F (ranges B C ω) ∂μ) = 0 := by
  have hr := (P.restart hc).orig
  have he : IntegrableOn (F ∘ ranges B C) (endingHigh B C) μ ↔
      IntegrableOn (F ∘ ranges B C) (endingHigh B C)ᶜ μ := by
    have ht (A : Set Ω) := integrable_map_measure
      (f := ranges B C) (g := F) (μ := μ.restrict A)
      hm.aestronglyMeasurable hr.aemeasurable
    rw [IntegrableOn,IntegrableOn,← ht,← ht,P.signed_ranges hc]
  have hf : Integrable (F ∘ ranges B C) μ := by
    rw [← integrableOn_univ,← union_compl_self (endingHigh B C),integrableOn_union]
    exact ⟨hi.elim id he.mpr,hi.elim he.mp id⟩
  have hx := P.ranges_half hc F hm hf
  rw [hz,zero_div] at hx
  have ha := integral_add_compl (P.endingHigh_meas C) hf
  simp only [Function.comp_apply,hx,hz,zero_add] at ha
  exact ⟨hx,ha⟩

theorem Process.rank_centered (P : Process μ ℱ B) (hc : 0 < C) (n : ℕ)
    (H : Ω → ℝ) (hm : StronglyMeasurable[rankData B C n] H) (hi : MemLp H 2 μ) :
    (∫ ω, Turns.residual C n (ranges B C ω) * H ω ∂μ) = 0 := by
  have hr := P.data_restart hc
  have hf := hr.retention n
  have hInt : Integrable (fun ω => Turns.residual C n (ranges B C ω) * H ω) μ :=
    (hf.target.sub hf.pred).integrable_mul hi
  obtain ⟨g,hg,hg'⟩ := hm.exists_eq_measurable_comp
  let F := fun y x => Turns.residual C n x * g (y, Turns.keep n x)
  have hF (y : ℝ) : Measurable (F y) := (Turns.residual_meas C n).mul
    (hg.measurable.comp (measurable_const.prodMk (Turns.keep_meas n)))
  have hz (y : ℝ) : (∫ ω, F y (ranges B C ω) ∂μ) = 0 := by
    apply hr.centered n (fun x => g (y,Turns.keep n x))
      (hg.measurable.comp (measurable_const.prodMk (Turns.keep_meas n)))
    intro x z hx
    have he : Turns.keep n x = Turns.keep n z := by
      funext i
      by_cases hn : i < n <;> simp [Turns.keep,hn,hx]
    rw [he]
  have he (y : ℝ) : (fun ω => Turns.residual C n (ranges B C ω) * H ω) =ᵐ[μ.restrict
      (signed B C y)] (F y ∘ ranges B C) := by
    filter_upwards [ae_restrict_mem (P.signed_meas C y)] with ω hw
    simp only [hg',Function.comp_apply,rankView,F,show orientation B C ω = y from hw]
  have hu := he 1
  have hl := he (-1)
  rw [Process.signed_compl] at hl
  change _ =ᵐ[μ.restrict (endingHigh B C)] _ at hu
  have h₁ := (halves_zero P hc _ (hF 1) (Or.inl (Integrable.congr hInt.integrableOn hu)) (hz 1)).1
  have h₂ := (halves_zero P hc _ (hF (-1)) (Or.inr (Integrable.congr hInt.integrableOn hl)) (hz (-1))).2
  rw [← integral_add_compl (P.endingHigh_meas C) hInt,integral_congr_ae hu,integral_congr_ae hl]
  simp only [Function.comp_apply,h₁,h₂,add_zero]


theorem Process.rank_lift (P : Process μ ℱ B) (hc : 0 < C) (n : ℕ)
    {T H J : Ω → ℝ} (hf : Forecast μ (switchData B C) T H)
    (hm : Measurable[rankData B C n] J)
    (he : ∀ ω, H ω - J ω = Turns.residual C n (ranges B C ω) / 3) :
    Forecast μ (rankData B C n) T J := by
  have hi := (P.data_restart hc).retention n
  have hr : MemLp (fun ω => Turns.residual C n (ranges B C ω)) 2 μ :=
    hi.target.sub hi.pred
  have hj : J = H - (fun ω => Turns.residual C n (ranges B C ω) / 3) := by
    ext ω
    simp only [Pi.sub_apply,← he]
    ring
  have hJ : MemLp J 2 μ := by
    rw [hj]
    simp_rw [div_eq_mul_inv]
    exact hf.pred.sub (hr.mul_const _)
  have hs := rank_sub B C n
  refine ⟨hs.trans hf.subfield,hf.target,hJ,hm.stronglyMeasurable,?_⟩
  intro L hL hI
  have h₁ := hf.tested L (hL.mono hs) hI
  have h₂ := P.rank_centered hc n L hL hI
  have h₃ : Integrable (fun ω => (T ω - H ω) * L ω) μ :=
    (hf.target.sub hf.pred).integrable_mul hI
  have h₄ : Integrable (fun ω => Turns.residual C n (ranges B C ω) * L ω) μ :=
    hr.integrable_mul hI
  have h₅ (ω : Ω) : (T ω - J ω) * L ω = (T ω-H ω)*L ω +
      (Turns.residual C n (ranges B C ω)*L ω)/3 := by
    rw [hj, Pi.sub_apply]
    ring
  simp only [h₅]
  rw [integral_add h₃ (h₄.div_const _),integral_div,h₁,h₂,zero_div,add_zero]

/-- Exact optimal predictions of the three physical times given only
the terminal orientation and the first n descending turn levels. -/
theorem Process.rank_forecasts (P : Process μ ℱ B) (hc : 0 < C) (n : ℕ) :
    let q := Turns.estimate C n ∘ ranges B C
    Forecast μ (rankData B C n) (time B C) (cert C q) ∧
    Forecast μ (rankData B C n) (earlier B C) (early q) ∧
    Forecast μ (rankData B C n) (maximumTime B C) (launch C q (bit (endingHigh B C))) := by
  intro q
  obtain ⟨ht,hu,hx,_⟩ := P.switch_forecasts hc
  obtain ⟨hq,hb⟩ := rank_meas B C n
  refine ⟨P.rank_lift hc n ht ?_ ?_,P.rank_lift hc n hu ?_ ?_,P.rank_lift hc n hx ?_ ?_⟩
  · exact measurable_const.mul (measurable_const.add hq)
  · intro ω; simp only [cert,quadratic,q,Function.comp_apply,Turns.residual]; ring
  · exact measurable_const.mul hq
  · intro ω; simp only [early,quadratic,q,Function.comp_apply,Turns.residual]; ring
  · exact measurable_const.mul ((measurable_const.mul hb).add hq)
  · intro ω; simp only [launch,quadratic,q,Function.comp_apply,Turns.residual]; ring

assert_kernel_only Process.rank_forecasts
end TetraStereo.Engine.RingSaddle.Wiener
end
