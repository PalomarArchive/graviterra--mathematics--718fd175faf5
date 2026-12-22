module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorSplitExact
public import TetraStereo.Engine.RingRotorPopulation

@[expose] public section

/-!
# Complete null-event criterion for split trajectories from arbitrary initial ensembles
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound
namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι)

theorem measurable_traces (hm : S.Regular) :
    Measurable (fun z : Phase ι × Kicks ι => S.positions z.1 z.2) := by
  have hu (n : ℕ) : Measurable (fun z : Phase ι × Kicks ι => S.orbit z.1 z.2 n) := by
    induction n with
    | zero => exact measurable_fst
    | succ n ih =>
      have hb := hm.1 n
      have ha := hm.2 n
      let w := fun z : Phase ι × Kicks ι => S.orbit z.1 z.2 n
      have hu : Measurable w := ih
      have hv : Measurable (fun z => S.speed n (w z)) := by
        unfold speed
        exact Measurable.of_eval fun i => by fun_prop
      have hz : Measurable (fun z i => S.decay i n * S.speed n (w z) i +
          S.noise i n * z.2 (i,n)) := Measurable.of_eval fun i => by fun_prop
      have hq : Measurable (fun z i => (w z).1 i + S.a n * S.speed n (w z) i +
          S.b n * (S.decay i n * S.speed n (w z) i + S.noise i n * z.2 (i,n))) :=
        Measurable.of_eval fun i => by fun_prop
      exact hq.prodMk (hz.add (ha.comp hq))
  exact Measurable.of_eval fun n => (hu (n+1)).fst

def population (π : Measure (Phase ι)) : Measure (ℕ → ι → ℝ) :=
  (π.prod (white (ι × ℕ))).map (fun z => S.positions z.1 z.2)


/-- No density or nondegeneracy condition on the launches. The future bath is
independent of the launch. Probabilities can still differ inside a null class. -/
theorem ensemble [Finite ι] (hm : S.Regular)
    (π ρ : Measure (Phase ι)) [SFinite π] [SFinite ρ] :
    (S.population π ≪ S.population ρ ↔ π.map S.kept ≪ ρ.map S.kept) ∧
    (S.population π ⟂ₘ S.population ρ ↔ π.map S.kept ⟂ₘ ρ.map S.kept) := by
  obtain ⟨D,hD,hd⟩ := S.universal_decoder hm
  have hf := S.measurable_traces hm
  refine ReadLaw.populations π ρ (τ := white (ι × ℕ)) hf (S.measurable_kept hm)
    (hf.comp ((S.measurable_source hm).prodMap measurable_id)) hD ?_ ?_
  · intro u
    exact ⟨(S.kept_iff _ _ hm).1.mpr (S.kept_source (S.kept u)).symm,
      (S.kept_iff _ _ hm).1.mpr (S.kept_source (S.kept u))⟩
  · filter_upwards [hd] with w hw
    exact fun z => (hw (S.source z)).trans (S.kept_source z)

assert_kernel_only measurable_traces
assert_kernel_only ensemble

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
