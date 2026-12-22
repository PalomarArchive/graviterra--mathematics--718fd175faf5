module

public import TetraStereo.Engine.RingRotorSplitPoissonBrownian

@[expose] public section

/-!
# The terminal sign is fair independently of the whole switch sequence

At the largest observed level, a prescribed increment determines the
parity correction to the sign. This reduces a finite test to a test
strictly earlier in the filtration. Equality of the restricted laws
passes from finite projections to the observed path by uniqueness.
No reflecting map on the underlying probability space is required.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {C : ℝ} [IsProbabilityMeasure μ]

def signed (B : ℝ → Ω → ℝ) (C y : ℝ) := {ω | orientation B C ω = y}

namespace Process

omit [IsProbabilityMeasure μ] in
theorem signed_meas (P : Process μ ℱ B) (C y : ℝ) : MeasurableSet (signed B C y) :=
  P.history_sub C _ (measurableSet_eq_fun (P.observed C) measurable_const)

omit m in
theorem signed_compl (B : ℝ → Ω → ℝ) (C : ℝ) : signed B C (-1) = (endingHigh B C)ᶜ := by
  ext ω
  change 2*Extrema.mark (track B ω) C - 1 = -1 ↔ ¬2*Extrema.mark (track B ω) C - 1 = 1
  rcases Extrema.mark_cases (track B ω) C with hm|hm <;> norm_num [hm]

variable {ι : Type*} [LinearOrder ι] {e : ι → ℝ} {s : Finset ι} {i : ι}
  {k n : ℕ}

theorem signed_step (P : Process μ ℱ B) (f : ι → ℕ) (hi : 0 < e i) (hi' : e i < C)
    (hs : ∀ a ∈ s, 0 < e a ∧ e a < e i) (hn : n+k = f i) (y : ℝ) :
    μ.real ({ω | ∀ a ∈ insert i s, turnsSeen B (e a) C ω + k = f a} ∩ signed B C y) =
      μ.real ({ω | ∀ a ∈ s, turnsSeen B (e a) (e i) ω + f i = f a} ∩
        signed B (e i) ((-1)^n * y)) *
        (Real.exp (-Real.log (C / e i)) * Real.log (C / e i)^n / n.factorial) := by
  have hp : MeasurableSet[P.history (e i)]
      {ω | ∀ a ∈ s, turnsSeen B (e a) (e i) ω + f i = f a} := by
    simp only [ofPred_forall]
    exact MeasurableSet.biInter (Finset.countable_toSet s) fun a ha =>
      (P.counts.meas (hs a ha).1 (hs a ha).2)
        (show MeasurableSet {j | j + f i = f a} from .of_discrete)
  have hm : MeasurableSet[P.history (e i)] (signed B (e i) ((-1)^n * y)) :=
    measurableSet_eq_fun (P.observed _) measurable_const
  rw [← P.poisson hi hi' _ (hp.inter hm) n]
  apply measureReal_congr
  filter_upwards [P.path,P.actual] with ω hw ha
  have ht : ∀ a ∈ s, turnsSeen B (e a) C ω =
      turnsSeen B (e a) (e i) ω + turnsSeen B (e i) C ω := by
    intro a he
    rw [ha _ _ (hs a he).1 ((hs a he).2.trans hi'),ha _ _ (hs a he).1 (hs a he).2,
      ha _ _ hi hi']
    exact hw.turns_count_add (hs a he).1 (hs a he).2.le hi'.le
  have hb : orientation B C ω =
      (-1)^turnsSeen B (e i) C ω * orientation B (e i) ω := by
    rw [ha _ _ hi hi']
    exact hw.parity hi hi'.le
  change ((∀ a ∈ insert i s, turnsSeen B (e a) C ω + k = f a) ∧ orientation B C ω = y) ↔
    ((∀ a ∈ s, turnsSeen B (e a) (e i) ω + f i = f a) ∧
      orientation B (e i) ω = (-1)^n*y) ∧ turnsSeen B (e i) C ω = n
  simp only [Finset.forall_mem_insert,← hn,Nat.add_left_inj]
  rw [and_assoc,and_comm]
  apply and_congr_left
  intro he
  apply and_congr
  · apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    rw [ht a ha,he,add_assoc]
  · rw [hb,he]
    have hs : (-1:ℝ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    constructor
    · rintro rfl
      rw [← mul_assoc,hs,one_mul]
    · intro h
      rw [h,← mul_assoc,hs,one_mul]

theorem signed_finite (P : Process μ ℱ B) (he : StrictMono e)
    (f : ι → ℕ) (s : Finset ι) (C : ℝ) (k : ℕ) (hc : 0 < C)
    (hs : ∀ a ∈ s, 0 < e a ∧ e a < C) (y : ℝ) (hy : y = -1 ∨ y = 1) :
    μ.real ({ω | ∀ a ∈ s, turnsSeen B (e a) C ω + k = f a} ∩ signed B C y) =
      μ.real ({ω | ∀ a ∈ s, turnsSeen B (e a) C ω + k = f a} ∩ signed B C (-y)) := by
  induction s using Finset.induction_on_max generalizing C k y with
  | empty =>
    have hn : -y = -1 ∨ -y = 1 := by rcases hy with rfl|rfl <;> simp
    simp [signed,P.fair_endpoint hc hy,P.fair_endpoint hc hn]
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hs
    obtain ⟨⟨hi0,hic⟩,hs'⟩ := hs
    have hs'' : ∀ a ∈ s, 0 < e a ∧ e a < e i := fun a ha => ⟨(hs' a ha).1,he (hi a ha)⟩
    by_cases hk : k ≤ f i
    · have hn := Nat.sub_add_cancel hk
      have hp (n : ℕ) : (-1:ℝ)^n * y = -1 ∨ (-1:ℝ)^n * y = 1 := by
        induction n with
        | zero => simpa using hy
        | succ n ih =>
          rw [pow_succ',mul_assoc]
          rcases ih with ih|ih <;> simp [ih]
      rw [P.signed_step f hi0 hic hs'' hn y,P.signed_step f hi0 hic hs'' hn (-y),
        mul_neg,ih _ _ hi0 hs'' _ (hp _)]
    · have hx (a : ℕ) : a+k ≠ f i := by omega
      simp [hx]

theorem signed_observation (P : Process μ ℱ B) (hc : 0 < C) :
    (μ.restrict (endingHigh B C)).map (Turns.observation (turnsSeen B) C) =
      (μ.restrict (endingHigh B C)ᶜ).map (Turns.observation (turnsSeen B) C) := by
  let z := Turns.observation (turnsSeen B) C
  let Q := fun I : Finset (Turns.Level C) =>
    ((μ.restrict (signed B C (-1))).map z).map (I.restrict (π := fun _ => ℕ))
  have (I : Finset (Turns.Level C)) : IsFiniteMeasure (Q I) := by unfold Q; infer_instance
  rw [← signed_compl B C]
  refine IsProjectiveLimit.unique (α := fun _ : Turns.Level C => ℕ) (P := Q) ?_ (fun _ => rfl)
  intro I
  unfold Q z
  have hm := P.counts.observation_orig hc
  have hr := I.measurable_restrict (X := fun _ => ℕ)
  rw [Measure.map_map hr hm,Measure.map_map hr hm]
  apply Measure.ext_of_singleton
  intro v
  let f (q : Turns.Level C) := if hq : q ∈ I then v ⟨q,hq⟩ else 0
  have he (z : Turns.Level C → ℕ) : I.restrict z = v ↔ ∀ q ∈ I, z q = f q := by
    constructor
    · intro hh q hq
      simp only [f,dite_eq_left hq]
      exact congrFun hh ⟨q,hq⟩
    · intro hh
      funext q
      simpa only [f,dite_eq_left q.property] using! hh q.val q.property
  have ht := hr.comp hm
  rw [Measure.map_apply ht (measurableSet_singleton v),
    Measure.map_apply ht (measurableSet_singleton v),
    Measure.restrict_apply (ht (measurableSet_singleton v)),
    Measure.restrict_apply (ht (measurableSet_singleton v)),← measureReal_eq_measureReal_iff]
  have hh := P.signed_finite (Turns.val_mono C) f I C 0 hc (fun q _ => q.property)
    1 (Or.inr rfl)
  simp only [preimage,Function.comp_apply,mem_singleton_iff,he,Turns.observation,
    Nat.add_zero] at hh ⊢
  exact hh

/-- Restricted path laws coincide before normalization. Each has mass one half. -/
theorem signed_ranges (P : Process μ ℱ B) (hc : 0 < C) :
    (μ.restrict (endingHigh B C)).map (ranges B C) =
      (μ.restrict (endingHigh B C)ᶜ).map (ranges B C) := by
  have hm := P.counts.observation_orig hc
  rw [ranges,Turns.sequence,← Measure.map_map (Turns.recover_meas C) hm,
    P.signed_observation hc,Measure.map_map (Turns.recover_meas C) hm]

theorem ranges_half (P : Process μ ℱ B) (hc : 0 < C) (F : Turns.Path → ℝ)
    (hf : Measurable F) (hi : Integrable (fun ω => F (ranges B C ω)) μ) :
    (∫ ω in endingHigh B C, F (ranges B C ω) ∂μ) =
      (∫ ω, F (ranges B C ω) ∂μ) / 2 := by
  have hr := (P.restart hc).orig
  have he : (∫ ω in endingHigh B C, F (ranges B C ω) ∂μ) =
      (∫ ω in (endingHigh B C)ᶜ, F (ranges B C ω) ∂μ) := by
    rw [← integral_map hr.aemeasurable hf.aestronglyMeasurable,P.signed_ranges hc,
      integral_map hr.aemeasurable hf.aestronglyMeasurable]
  have hs := integral_add_compl (P.endingHigh_meas C) hi
  linarith

theorem turn_moments (P : Process μ ℱ B) (hc : 0 < C) :
    Predict.TurnMoments μ C (quadratic (ranges B C)) (bit (endingHigh B C)) := by
  have h := P.restart hc
  have hm := P.endingHigh_meas C
  refine ⟨hc,h.quad_second.1,(memLp_const _).indicator hm.nullMeasurableSet,
    h.mean2,h.quad_second.2,?_,?_,?_⟩
  · rw [bit,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    exact P.fair_endpoint hc (Or.inr rfl)
  · filter_upwards with ω
    by_cases hx : ω ∈ endingHigh B C <;> simp [bit,hx]
  · have hi : Integrable (quadratic (ranges B C)) μ := (h.moment (Or.inl rfl)).1
    have hv (ω : Ω) : bit (endingHigh B C) ω * quadratic (ranges B C) ω =
        (endingHigh B C).indicator (quadratic (ranges B C)) ω := by
      by_cases he : ω ∈ endingHigh B C <;> simp [bit,he]
    simp only [hv]
    rw [integral_indicator hm]
    exact (P.ranges_half hc _ (total_meas 1) hi).trans (by
      change (∫ ω, quadratic (ranges B C) ω ∂μ) / 2 = _
      rw [h.mean2]
      ring)

end Process
assert_kernel_only Process.signed_finite
assert_kernel_only Process.signed_ranges
assert_kernel_only Process.ranges_half
assert_kernel_only Process.turn_moments
end TetraStereo.Engine.RingSaddle.Wiener
end
