module

public import TetraStereo.Engine.RingRotorSplitExtremaCylinder
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-!
# No future sign observation improves an adapted sign forecast
Conditional parity holds for events of the entire stopping-time history.
Its weighted form peels the highest range off a finite sign cylinder.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Wiener
open Switch

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {q c d C : ℝ} {X Y : Ω → ℝ} {A : Set Ω}
  [IsProbabilityMeasure μ]

theorem Process.weighted_change (P : Process μ ℱ B) (hc : 0 < c) (hd : c ≤ d)
    (hX : Integrable X μ) (hm : Measurable[P.history c] X)
    (ha : MeasurableSet[P.history c] A) :
    (∫ ω in A ∩ change (orientation B) c d, X ω ∂μ) =
      (∫ ω in A, X ω ∂μ) * Switch.flip c d := by
  let D := change (orientation B) c d
  have hD : MeasurableSet D :=
    (measurableSet_eq_fun ((P.observed c).mono (P.history_sub c) le_rfl)
      ((P.observed d).mono (P.history_sub d) le_rfl)).compl
  let F := D.indicator (1 : Ω → ℝ)
  have hF : Integrable F μ := (integrable_const (1:ℝ)).indicator hD
  have hcond : (fun _ => Switch.flip c d) =ᵐ[μ] μ[F | P.history c] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (P.history_sub c) hF
      (fun _ _ _ => (integrable_const _).integrableOn) _
      stronglyMeasurable_const.aestronglyMeasurable
    intro E he _
    unfold F
    rw [setIntegral_const,smul_eq_mul,setIntegral_indicator hD]
    simpa only [D,Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one] using
      (P.sign_chain.parity c d hc hd E he).symm
  have he : X * F = D.indicator X := by
    funext ω
    by_cases hw : ω ∈ D <;> simp [hw,F]
  have hi : Integrable (X * F) μ := he.symm ▸ hX.indicator hD
  rw [← setIntegral_indicator hD,← he,← integral_mul_const]
  refine (setIntegral_condExp (P.history_sub c) hi ha).symm.trans (integral_congr_ae ?_)
  exact ae_restrict_of_ae ((condExp_mul_of_stronglyMeasurable_left
    hm.stronglyMeasurable hi hF).trans ((EventuallyEq.refl _ X).mul hcond.symm))

private theorem add_sign (P : Process μ ℱ B) (hc : 0 < c) (hd : c ≤ d)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hmX : Measurable[P.history c] X)
    (hmY : Measurable[P.history c] Y) (ha : MeasurableSet[P.history c] A) (v : ℝ)
    (he : (∫ ω in A, X ω ∂μ) = ∫ ω in A, Y ω ∂μ)
    (hs : (∫ ω in A ∩ {ω | orientation B c ω = v}, X ω ∂μ) =
      ∫ ω in A ∩ {ω | orientation B c ω = v}, Y ω ∂μ) :
    (∫ ω in A ∩ {ω | orientation B d ω = v}, X ω ∂μ) =
      ∫ ω in A ∩ {ω | orientation B d ω = v}, Y ω ∂μ := by
  let S := {ω | orientation B c ω = v}
  let T := {ω | orientation B d ω = v}
  let D := change (orientation B) c d
  have hS : MeasurableSet[P.history c] S := measurableSet_eq_fun (P.observed _) measurable_const
  have hv := P.history_sub _ _ hS
  have hD : MeasurableSet D :=
    (measurableSet_eq_fun ((P.observed c).mono (P.history_sub c) le_rfl)
      ((P.observed d).mono (P.history_sub d) le_rfl)).compl
  by_cases hn : T.Nonempty
  · obtain ⟨w,hw⟩ := hn
    have hv' : v = -1 ∨ v = 1 := (show orientation B d w = v from hw) ▸ sign_cases B d w
    have h₁ : (A ∩ T) ∩ S = (A ∩ S) \ D := by
      ext ω
      simp only [D,S,T,change,mem_inter_iff,mem_ofPred_eq]
      grind
    have h₂ : (A ∩ T) \ S = (A \ S) ∩ D := by
      ext ω
      simp only [D,S,T,change,mem_inter_iff,mem_ofPred_eq]
      rcases hv' with rfl|rfl <;> rcases sign_cases B c ω with h|h <;>
        rcases sign_cases B d ω with g|g <;> norm_num [h,g]
    have h₃ : (∫ ω in A \ S, X ω ∂μ) = ∫ ω in A \ S, Y ω ∂μ := by
      linarith only [he,hs,integral_inter_add_sdiff (s := A) hv hX.integrableOn,
        integral_inter_add_sdiff (s := A) hv hY.integrableOn]
    change (∫ ω in A ∩ T, X ω ∂μ) = ∫ ω in A ∩ T, Y ω ∂μ
    rw [← integral_inter_add_sdiff hv hX.integrableOn,
      ← integral_inter_add_sdiff hv hY.integrableOn,h₁,h₂,
      P.weighted_change hc hd hX hmX (ha.diff hS),
      P.weighted_change hc hd hY hmY (ha.diff hS),h₃]
    have hx := integral_inter_add_sdiff (s := A ∩ S) hD hX.integrableOn
    have hy := integral_inter_add_sdiff (s := A ∩ S) hD hY.integrableOn
    rw [P.weighted_change hc hd hX hmX (ha.inter hS),hs] at hx
    rw [P.weighted_change hc hd hY hmY (ha.inter hS)] at hy
    linarith only [hx,hy,hs]
  · change (∫ ω in A ∩ T, X ω ∂μ) = ∫ ω in A ∩ T, Y ω ∂μ
    simp [not_nonempty_iff_eq_empty.mp hn]

theorem Process.cylinders_later (P : Process μ ℱ B) (hq : 0 < q) (_hqC : q ≤ C)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hmX : Measurable[P.history q] X)
    (hmY : Measurable[P.history q] Y) (h : CylinderLaw μ B q X Y) :
    CylinderLaw μ B C X Y := by
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro _ y
    exact h ∅ (by simp) y
  | insert d t hd ih =>
    intro hs y
    have hm : ∀ x ∈ t, x ∈ Ioc 0 C := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    by_cases hdq : d ≤ q
    · apply h
      intro x hx
      refine ⟨(hs x hx).1,?_⟩
      rcases Finset.mem_insert.mp hx with rfl|ht
      · exact hdq
      · exact (hd _ ht).le.trans hdq
    let c := (insert q t).max' (Finset.insert_nonempty q t)
    have hqc : q ≤ c := Finset.le_max' _ q (Finset.mem_insert_self q t)
    have htc : ∀ x ∈ t, x ∈ Ioc 0 c := fun x hx =>
      ⟨(hm x hx).1,Finset.le_max' _ x (Finset.mem_insert_of_mem hx)⟩
    have hc : c = q ∨ c ∈ t :=
      Finset.mem_insert.mp (Finset.max'_mem _ (Finset.insert_nonempty q t))
    have hcd : c ≤ d := by
      rcases hc with he|he
      · exact he.le.trans (le_of_not_ge hdq)
      · exact (hd c he).le
    have he : cylinder B (insert d t) y = cylinder B t y ∩ {ω | orientation B d ω = y d} := by
      ext ω
      simp [cylinder, and_comm]
    rw [he]
    apply add_sign P (hq.trans_le hqc) hcd hX hY (hmX.mono (P.history_mono hqc) le_rfl)
      (hmY.mono (P.history_mono hqc) le_rfl)
      (P.sign_sub c _ (cylinder_seen B htc y)) _ (ih hm y)
    rcases hc with heq|ht
    · apply P.sign_integral hX hY h
      rw [← heq]
      exact (cylinder_seen B htc y).inter
        (measurableSet_eq_fun (sign_seen B ⟨hq.trans_le hqc,le_rfl⟩) measurable_const)
    · by_cases hv : y c = y d
      · have hsub : cylinder B t y ⊆ {ω | orientation B c ω = y d} :=
          fun _ hw => (hw c ht).trans hv
        rw [inter_eq_self_of_subset_left hsub]
        exact ih hm y
      · have hem : cylinder B t y ∩ {ω | orientation B c ω = y d} = ∅ := by
          apply eq_empty_of_forall_notMem
          exact fun _ hh => hv ((hh.1 c ht).symm.trans hh.2)
        simp [hem]

assert_kernel_only Process.weighted_change
assert_kernel_only Process.cylinders_later
end TetraStereo.Engine.RingSaddle.Wiener
end
