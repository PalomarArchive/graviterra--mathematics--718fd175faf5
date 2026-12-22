module

public import TetraStereo.Engine.RingRotorSplitWienerExit

@[expose] public section

/-!
# Fair exit and the conditional two-barrier rule

For every event known by the smaller first exit, bounded optional sampling
yields the probability of leaving a larger interval through its upper
endpoint. This works with every admissible filtration.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {l h a b t : ℝ} {E : Set Ω}

theorem Process.exit_before (H : Process μ ℱ B) (ha : a ≤ l) (hb : h ≤ b) :
    Before (first B l h) (leaves B l h) (first B a b) (leaves B a b) := by
  intro t _ ω hw
  obtain ⟨s,hs,he⟩ := (H.left_iff _ _ _ _).mp hw
  exact (H.left_iff _ _ _ _).mpr ⟨s,hs,he.imp (fun x => x.trans ha) (fun x => hb.trans x)⟩

theorem Process.exit_cap (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (ω : Ω) :
    |B (cap (first B l h) (leaves B l h) t ω) ω| ≤ h-l := by
  have hi := H.inside (ω := ω) hl hh ((H.exit_stop l h).cap_mem ht ω).1 (by
    intro s hs
    have hle := hs.2.le.trans ((H.exit_stop l h).cap_mem ht ω).2
    have hs' : ω ∉ reached (first B l h) (leaves B l h) s := by
      intro hsw
      have he : cap (first B l h) (leaves B l h) t ω = first B l h ω :=
        ite_eq_left (reached_mono hle hsw)
      exact hs.2.not_ge (he.le.trans hsw.2)
    exact ⟨lt_of_not_ge fun hw => hs' ((H.left_iff _ _ _ _).mpr
      ⟨s,⟨hs.1,le_rfl⟩,Or.inl hw⟩),lt_of_not_ge fun hw => hs' ((H.left_iff _ _ _ _).mpr
      ⟨s,⟨hs.1,le_rfl⟩,Or.inr hw⟩)⟩)
  exact abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩

variable [IsProbabilityMeasure μ]

theorem Process.exit_finite (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h) :
    ∀ᵐ ω ∂μ, ω ∈ leaves B l h :=
  H.finite (H.exit_stop _ _) (fun _ ht => Eventually.of_forall (H.exit_cap hl hh ht))

theorem Process.exit_expansion (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h) (E : Set Ω) :
    (∫ ω in E, exitValue B l h ω ∂μ) =
      μ.real E*l + μ.real (E ∩ upper B l h)*(h-l) := by
  have he : exitValue B l h =ᵐ[μ]
      fun ω => l + (upper B l h).indicator (fun _ => h-l) ω := by
    filter_upwards [H.exit_finite hl hh] with ω hw
    by_cases ht : exitValue B l h ω = h
    · simp [upper,ht]
    · have hn := (H.at_boundary hl hh hw).resolve_right ht
      rw [indicator_of_notMem (show ω ∉ upper B l h from ht),add_zero]
      exact hn
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_add (integrable_const _)
    ((integrable_const _).indicator (H.upper_meas _ _)),setIntegral_indicator (H.upper_meas _ _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]

theorem Process.exit_sample (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h)
    (he : Known ℱ (first B l h) (leaves B l h) E) :
    (∫ ω in E, B (time B (h-l) ω) ω ∂μ) = ∫ ω in E, exitValue B l h ω ∂μ := by
  have hx := sub_nonneg.mpr (hl.trans hh)
  exact (H.fair.nested (H.exit_stop _ _) (H.range_stop _) (H.exit_before_range l h) he
    (H.arrival hx) (show 0 < h-l+1 by positivity)
    (fun _ => Eventually.of_forall fun ω => (H.range_bound hx (by positivity) ω).trans_lt
      (lt_add_one _))
    (fun _ => Eventually.of_forall fun ω => (H.exit_cap hl hh (by positivity) ω).trans_lt
      (lt_add_one _))).symm

theorem Process.upper_probability (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h)
    (hlh : l < h) : μ.real (upper B l h) = -l/(h-l) := by
  have he := H.exit_sample hl hh (H.exit_stop l h).known_univ
  rw [H.exit_expansion hl hh,setIntegral_univ,probReal_univ,univ_inter,
    H.range_mean (sub_nonneg.mpr hlh.le)] at he
  apply (eq_div_iff (sub_pos.mpr hlh).ne').mpr
  linarith

theorem Process.conditional_exit (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h)
    (ha : a ≤ l) (hb : h ≤ b) (hab : a < b)
    (he : Known ℱ (first B l h) (leaves B l h) E) :
    μ.real (E ∩ upper B a b) =
      (μ.real E * (l-a) + μ.real (E ∩ upper B l h)*(h-l))/(b-a) := by
  have hx := sub_pos.mpr hab
  have hq : (∫ ω in E, exitValue B l h ω ∂μ) = ∫ ω in E, exitValue B a b ω ∂μ :=
    H.fair.nested (H.exit_stop _ _) (H.exit_stop _ _) (H.exit_before ha hb) he
      (H.exit_finite (ha.trans hl) (hh.trans hb)) (show 0 < b-a+1 by positivity)
      (fun _ => Eventually.of_forall fun ω =>
        (H.exit_cap (ha.trans hl) (hh.trans hb) (by positivity) ω).trans_lt (lt_add_one _))
      (fun _ => Eventually.of_forall fun ω =>
        (H.exit_cap hl hh (by positivity) ω).trans_lt (by linarith))
  rw [H.exit_expansion hl hh,H.exit_expansion (ha.trans hl) (hh.trans hb)] at hq
  apply (eq_div_iff hx.ne').mpr
  linarith

assert_kernel_only Process.upper_probability
assert_kernel_only Process.conditional_exit
end TetraStereo.Engine.RingSaddle.Wiener
