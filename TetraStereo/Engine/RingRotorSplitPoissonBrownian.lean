module

public import TetraStereo.Engine.RingRotorSplitPoissonRatios
public import TetraStereo.Engine.RingRotorSplitSwitchBrownian
public import TetraStereo.Engine.RingRotorSplitExtremaLast
public import TetraStereo.Engine.RingRotorSplitClock

@[expose] public section

/-!
# Brownian turn ranges, successive ratios and extreme times

The count versions in the stopping filtration determine an adapted
decreasing sequence. Its range is exactly the set of actual turns below
the terminal range. The first point of that sequence identifies the
earlier final record time.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {C : ℝ} [IsProbabilityMeasure μ]

def ranges (B : ℝ → Ω → ℝ) := Turns.sequence (turnsSeen B)

def endingHigh (B : ℝ → Ω → ℝ) (C : ℝ) := {ω | orientation B C ω = 1}

/-- The observed data consist only of the final sign and switch ranges. -/
@[instance_reducible] def switchData (B : ℝ → Ω → ℝ) (C : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (orientation B C ω,ranges B C ω)) inferInstance

omit m in
theorem endingHigh_data (B : ℝ → Ω → ℝ) (C : ℝ) :
    MeasurableSet[switchData B C] (endingHigh B C) :=
  ⟨{p | p.1 = 1},measurableSet_eq_fun measurable_fst measurable_const,rfl⟩

namespace Process

theorem counts (P : Process μ ℱ B) : Turns.Process μ P.history (turnsSeen B) := by
  refine ⟨fun c _ => P.history_sub c,fun _ h => P.history_mono h,
    fun hc hd => P.sign_chain.count_meas hc hd,?_,fun hc hd => P.poisson hc hd⟩
  intro a c d ha hac hcd
  filter_upwards [P.actual,P.path] with ω hw hp
  rw [hw a d ha (hac.trans hcd),hw a c ha hac,hw c d (ha.trans hac) hcd]
  exact hp.turns_count_add ha hac.le hcd.le

theorem restart (P : Process μ ℱ B) (hc : 0 < C) :
    Restart μ (P.history C) C (ranges B C) :=
  P.counts.restart hc

theorem data_sub (P : Process μ ℱ B) (C : ℝ) : switchData B C ≤ P.history C :=
  ((P.observed C).prodMk (P.counts.sequence_meas C)).comap_le

theorem data_restart (P : Process μ ℱ B) (hc : 0 < C) :
    Restart μ (switchData B C) C (ranges B C) := by
  have h := P.restart hc
  refine ⟨(P.data_sub C).trans h.sub,?_,h.bound,h.law⟩
  exact fun _ ht => ⟨_,measurable_snd ht,rfl⟩

theorem ratios (P : Process μ ℱ B) (hc : 0 < C) :
    μ.map (Turns.ratios C ∘ ranges B C) = Turns.iid :=
  P.counts.ratio_law hc

theorem enumeration (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, range (ranges B C ω) = Extrema.turns (track B ω) 0 C := by
  have ha := P.counts.enumerates (B := fun ω => {x | Extrema.Switch (track B ω) x})
    hc (fun q hq hq' => P.actual.mono fun ω hw => hw _ _ hq hq')
    (P.path.mono fun ω hw q hq hq' => hw.turns_finite hq hq'.le)
  filter_upwards [ha] with ω hw
  refine hw.trans ?_
  ext x
  exact ⟨fun h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.1,h.1.2⟩,h.2⟩⟩

theorem no_fixed_turn (P : Process μ ℱ B) (C : ℝ) :
    ∀ᵐ ω ∂μ, ¬ Extrema.Switch (track B ω) C := by
  by_cases hc : 0 < C
  · have hp : 0 < C+1 := by linarith
    filter_upwards [P.enumeration hp,(P.restart hp).avoids hp C] with ω hw hx
    rw [hw] at hx
    exact fun he => hx ⟨⟨hc.le,by linarith⟩,he⟩
  exact Eventually.of_forall fun _ he => hc he.1

theorem last_range (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, IsGreatest (Extrema.turns (track B ω) 0 C) (ranges B C ω 0) := by
  filter_upwards [P.enumeration hc,(P.restart hc).valid hc] with ω hw hv
  rw [← hw]
  refine ⟨mem_range_self _,?_⟩
  rintro _ ⟨i,rfl⟩
  exact hv.ordered.antitone (Nat.zero_le i)

theorem last_turn (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, Extrema.early (track B ω) C = time B (ranges B C ω 0) ω ∧
      max (Extrema.firstTime (track B ω) (Extrema.high (track B ω) C))
        (Extrema.firstTime (track B ω) (Extrema.low (track B ω) C)) = time B C ω := by
  filter_upwards [P.last_range hc,P.path] with ω hw hp using hp.last_turn hw

theorem endingHigh_meas (P : Process μ ℱ B) (C : ℝ) : MeasurableSet (endingHigh B C) :=
  P.history_sub C _ (P.data_sub C _ (endingHigh_data B C))

/-- The selector of the two range times is the first time of the final maximum. -/
theorem maximum_time (P : Process μ ℱ B) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, chooseTime (endingHigh B C) (time B C)
        (fun ω => Extrema.early (track B ω) C) ω =
      Extrema.firstTime (track B ω) (Extrema.high (track B ω) C) := by
  filter_upwards [P.last_turn hc,P.path] with ω hw hp
  have he := hp.endpoint hc
  have ht := hp.time_endpoint hc
  have ha : ω ∈ endingHigh B C ↔ Extrema.mark (track B ω) C = 1 := by
    change 2 * Extrema.mark (track B ω) C - 1 = 1 ↔ _
    constructor <;> intro h <;> linarith
  have hv := hw.2
  rcases Extrema.mark_cases (track B ω) C with hm|hm
  · have hn : ω ∉ endingHigh B C := fun h => zero_ne_one (hm.symm.trans (ha.mp h))
    rw [hm] at he
    rw [show track B ω (Extrema.hit (track B ω) C) = Extrema.low (track B ω) C
      by linarith [hp.range_eq hc.le]] at ht
    rw [ht] at hv
    simp only [time,max_eq_right_iff] at hv
    simp [chooseTime,hn,Extrema.early,ht,min_eq_left hv]
  · rw [hm] at he
    rw [show track B ω (Extrema.hit (track B ω) C) = Extrema.high (track B ω) C
      by linarith [hp.range_eq hc.le]] at ht
    simp [chooseTime,ha.mpr hm,time,ht]

end Process
assert_kernel_only Process.restart
assert_kernel_only Process.data_restart
assert_kernel_only Process.ratios
assert_kernel_only Process.enumeration
assert_kernel_only Process.no_fixed_turn
assert_kernel_only Process.last_range
assert_kernel_only Process.last_turn
assert_kernel_only Process.maximum_time
end TetraStereo.Engine.RingSaddle.Wiener
end
