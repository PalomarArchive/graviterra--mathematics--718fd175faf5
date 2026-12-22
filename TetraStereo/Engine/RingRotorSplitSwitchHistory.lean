module

public import TetraStereo.Engine.RingRotorSplitSwitchPath
public import TetraStereo.Engine.RingRotorSplitWienerSeen

@[expose] public section

/-!
# Range filtration and versions of the endpoint process
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Switch
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ}

@[instance_reducible] def Process.history (P : Process μ ℱ B) (c : ℝ) : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ Known ℱ (time B c) (arrived B c) E
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ => by simp⟩
  measurableSet_compl E h := by
    refine ⟨h.1.compl,fun t ht => ?_⟩
    have h₀ := (P.range_stop c).visible _ ht
    have h₁ := h.2 t ht
    rw [show reached (time B c) (arrived B c) t ∩ Eᶜ =
      reached (time B c) (arrived B c) t \ (reached (time B c) (arrived B c) t ∩ E)
      from by ext; simp]
    exact h₀.diff h₁
  measurableSet_iUnion E h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun t ht => ?_⟩
    rw [inter_iUnion]
    exact MeasurableSet.iUnion fun i => (h i).2 t ht

theorem Process.history_sub (P : Process μ ℱ B) (c : ℝ) : P.history c ≤ m :=
  fun _ he => he.1

theorem Process.history_mono (P : Process μ ℱ B) (hd : c ≤ d) :
    P.history c ≤ P.history d := by
  intro E hE
  refine ⟨hE.1,fun t ht => ?_⟩
  have hr := P.range_before hd t ht
  rw [← inter_eq_self_of_subset_left hr,inter_assoc]
  exact ((P.range_stop d).visible _ ht).inter (hE.2 t ht)

def orientation (B : ℝ → Ω → ℝ) (c : ℝ) (ω : Ω) :=
  2 * Extrema.mark (track B ω) c - 1

def location (B : ℝ → Ω → ℝ) (c : ℝ) (ω : Ω) := B (time B c ω) ω

theorem Process.observed (P : Process μ ℱ B) (c : ℝ) :
    Measurable[P.history c] (orientation B c) := by
  have hm : Measurable[P.history c] (fun ω => Extrema.mark (track B ω) c) :=
    fun _ ha => ⟨P.mark_meas c ha,(P.seen_mark c).known (P.range_stop c) ha⟩
  exact (measurable_const.mul hm).sub measurable_const

/-- Use a single exceptional event to obtain a jointly measurable modification.
The original sign at every deterministic level remains observable. -/
theorem Process.version [IsProbabilityMeasure μ] (P : Process μ ℱ B) :
    ∃ Y, Signs Y ∧ (∀ᵐ ω ∂μ, ∀ x > 0, Y x ω = orientation B x ω) ∧
      conservation Y (location B) μ := by
  obtain ⟨S,hsub,hS,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp P.path)
  have hp (ω : Ω) (hw : ω ∉ S) : Extrema.Path (track B ω) :=
    Classical.byContradiction fun h => hw (hsub h)
  classical
  let Y := fun x ω => if 0 < x then if ω ∈ S then (-1:ℝ) else orientation B x ω else -1
  have he : ∀ᵐ ω ∂μ, ∀ x > 0, Y x ω = orientation B x ω := by
    filter_upwards [ae_iff.mpr (show μ {ω | ¬ω ∉ S} = 0 by simpa using hzero)] with ω hw
    exact fun x hx => by simp [Y,hx,hw]
  refine ⟨Y,⟨joint ?_ ?_ ?_,?_⟩,he,?_⟩
  · intro x
    by_cases hx : 0 < x
    · simp only [Y,ite_eq_left hx]
      exact Measurable.ite hS measurable_const ((P.observed _).mono (P.history_sub _) le_rfl)
    · simp [Y,hx]
  · intro ω x hx
    have hz : ∀ᶠ z in 𝓝[<] x, 0 < z :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)
    by_cases hw : ω ∈ S
    · simp only [Y,ite_eq_left hx,ite_eq_left hw,ite_self]
      exact tendsto_const_nhds
    · have ht := (((hp ω hw).mark_left hx).const_mul 2).sub_const 1
      simp only [Y,ite_eq_left hx,ite_eq_right hw]
      exact ht.congr' (hz.mono fun z h => (ite_eq_left h).symm)
  · intro x hx ω
    simp [Y,not_lt.mpr hx]
  · intro x ω
    unfold Y orientation
    rcases Extrema.mark_cases (track B ω) x with h|h <;> split_ifs <;> norm_num [h]
  · intro x y hx hxy
    filter_upwards [P.path,he] with ω hw hy
    exact balance (y := fun x => Y x ω) hw hy hx hxy

assert_kernel_only Process.history_mono
assert_kernel_only Process.version
end TetraStereo.Engine.RingSaddle.Wiener
