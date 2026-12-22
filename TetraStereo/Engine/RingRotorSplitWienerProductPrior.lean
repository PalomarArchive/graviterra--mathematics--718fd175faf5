module

public import TetraStereo.Engine.RingRotorSplitWienerProductEarlier

@[expose] public section

/-!
# Limit of the conditional product below the last turn
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

theorem Process.prior_lap (P : Process μ ℱ B) (hc : 0 < C) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => lap (rates (priorLevel B C n ω)
      (ranges B (priorLevel B C n ω)) ω) s) atTop (𝓝 (lap (rates 0 (ranges B C) ω) s)) := by
  have ha := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun j : ℕ =>
    P.lap_turns (priorGrid_mem hc n j).1
  filter_upwards [ha,(P.restart hc).valid hc,P.summable_turns hc,P.enumeration hc,
    P.lap_ranges hc] with ω hw hv hr he hl
  let r := ranges B C ω
  have hit : Function.Injective (fun n : ℕ => r (n+1)) :=
    hv.ordered.injective.comp (add_left_injective 1)
  have ht : Summable (fun n : ℕ => r (n+1)^2) :=
    (summable_nat_add_iff 1).mpr hr
  have hprod : Multipliable (fun n : ℕ => rangeFactor (√(2*s)) (r (n+1))) :=
    (lap_hasProd ht hs).multipliable
  have hlim := priorLevel_left hv
  have hlt := tendsto_nhdsWithin_iff.mp hlim
  have hf := (factor_continuous hs (hv.positive 0)).tendsto.comp hlt.1
  rw [hl _ hs 0,rangeFactor_zero,one_mul,tprod_eq_zero_mul'
    (f := fun i => rangeFactor (√(2*s)) (r i)) hprod]
  apply (hf.mul_const _).congr'
  filter_upwards [hlt.2,hlt.1.eventually (lt_mem_nhds (hv.ordered (show (0:ℕ) < 1 by decide)))]
    with n h₁ h₂
  have hq : priorLevel B C n ω ∈ Ioo (r 1) (r 0) := ⟨h₂,h₁⟩
  have hk := hw n (turnCell B C n ω) s hs (priorLevel B C n ω)
  change lap (rates (priorLevel B C n ω) (ranges B (priorLevel B C n ω)) ω) s =
    rangeFactor (√(2*s)) (priorLevel B C n ω) *
      ∏' a : Extrema.turns (track B ω) 0 (priorLevel B C n ω),
        rangeFactor (√(2*s)) a at hk
  rw [tail_turns hv he hq,tprod_range _ hit] at hk
  exact hk.symm

assert_kernel_only Process.prior_lap
end TetraStereo.Engine.RingSaddle.Wiener
