module

public import TetraStereo.Engine.RingRotorSplitSwitchHistory
public import TetraStereo.Engine.RingRotorSplitWienerSampling

@[expose] public section

/-!
# Brownian switching from deterministic-time Gaussian increments

All conditioning events can use the original stopped filtration. The
counts refer to the actual discontinuities of the first-attainment mark,
including the left boundary and excluding the right boundary.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Switch
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ} [IsProbabilityMeasure μ]

theorem Process.fair_endpoint (P : Process μ ℱ B) (hc : 0 < c)
    {y : ℝ} (hy : y = -1 ∨ y = 1) :
    μ.real {ω | orientation B c ω = y} = 1/2 := by
  obtain ⟨Y,hY,he,hb⟩ := P.version
  have hs (x z : ℝ) (hx : 0 < x) (hz : x ≤ z) :
      (∫ ω, location B z ω ∂μ) = ∫ ω, location B x ω ∂μ := by
    unfold location
    rw [P.range_mean hx.le, P.range_mean (hx.le.trans hz)]
  have hm := hY.fair hc hb (fun _ hx => P.value_integrable hx.le) hs hy
  rw [probReal_univ] at hm
  refine (measureReal_congr ?_).trans hm
  filter_upwards [he] with ω hw
  rw [hw c hc]

theorem Process.sign_chain (P : Process μ ℱ B) :
    Chain μ P.history (orientation B) := by
  refine ⟨fun x _ => P.history_sub x, fun _ _ _ h => P.history_mono h,
    fun x _ => P.observed x, ?_⟩
  intro x z hx hz E hE
  obtain ⟨Y,hY,he,hb⟩ := P.version
  have hs (y : ℝ) (u : ℝ) (hu : x ≤ u) :
      (∫ ω in E ∩ {ω | Y x ω = y}, location B u ω ∂μ) =
      ∫ ω in E ∩ {ω | Y x ω = y}, location B x ω ∂μ := by
    have hA : MeasurableSet[P.history x] (E ∩ {ω | orientation B x ω = y}) :=
      hE.inter (measurableSet_eq_fun (P.observed _) measurable_const)
    have ht : (E ∩ {ω | Y x ω = y} : Set Ω) =ᵐ[μ] (E ∩ {ω | orientation B x ω = y} : Set Ω) := by
      filter_upwards [he] with ω hw
      change (ω ∈ E ∧ Y x ω = y) ↔ (ω ∈ E ∧ orientation B x ω = y)
      rw [hw x hx]
    rw [setIntegral_congr_set ht,setIntegral_congr_set (f := location B x) ht]
    exact P.range_sampling hx.le hu hA.2
  refine (measureReal_congr ?_).trans (hY.conditional hx hz hb
    (fun _ hw => P.value_integrable hw.le) (P.history_sub x _ hE) hs)
  filter_upwards [he] with ω hw
  change (ω ∈ E ∧ orientation B x ω ≠ orientation B z ω) ↔
    (ω ∈ E ∧ Y x ω ≠ Y z ω)
  rw [hw x hx,hw z (hx.trans_le hz)]

def turnsSeen (B : ℝ → Ω → ℝ) := count (orientation B)

theorem Process.actual (P : Process μ ℱ B) :
    ∀ᵐ ω ∂μ, ∀ x z : ℝ, 0 < x → x < z →
      turnsSeen B x z ω = (Extrema.turns (track B ω) x z).ncard := by
  filter_upwards [P.path] with ω hw
  exact fun _ _ hx hz => count_eq hw (fun _ _ => rfl) hx hz

theorem Process.poisson (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (E : Set Ω) (hE : MeasurableSet[P.history c] E) (k : ℕ) :
    μ.real (E ∩ {ω | turnsSeen B c d ω = k}) = μ.real E *
      (Real.exp (-Real.log (d/c)) * Real.log (d/c)^k / k.factorial) := by
  refine P.sign_chain.poisson hc hd ?_ hE k
  filter_upwards [P.path] with ω hw
  have ha := mesh_exact (Y := orientation B) hw (ω := ω) (fun _ _ => rfl) hc hd
  rw [count_stable ha]
  exact ha

theorem Process.turn_law (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (E : Set Ω) (hE : MeasurableSet[P.history c] E) (k : ℕ) :
    μ.real (E ∩ {ω | (Extrema.turns (track B ω) c d).ncard = k}) =
      μ.real E * (Real.exp (-Real.log (d/c)) * Real.log (d/c)^k / k.factorial) := by
  refine (measureReal_congr ?_).trans (P.poisson hc hd E hE k)
  filter_upwards [P.actual] with ω hw
  change (ω ∈ E ∧ (Extrema.turns (track B ω) c d).ncard = k) ↔
    (ω ∈ E ∧ turnsSeen B c d ω = k)
  rw [hw c d hc hd]

theorem Process.double (P : Process μ ℱ B) (hc : 0 < c) :
    μ.real {ω | Extrema.mark (track B ω) c ≠ Extrema.mark (track B ω) (2*c)} = 3/8 := by
  have he := P.sign_chain.parity c (2*c) hc (by linarith) univ MeasurableSet.univ
  rw [univ_inter,probReal_univ,one_mul,doubled hc] at he
  simpa only [change,orientation,ne_eq,sub_left_inj,mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)]
    using he

assert_kernel_only Process.fair_endpoint
assert_kernel_only Process.sign_chain
assert_kernel_only Process.turn_law
assert_kernel_only Process.double
end TetraStereo.Engine.RingSaddle.Wiener
