module

public import TetraStereo.Engine.RingRotorSplitPoissonBrownian

@[expose] public section

/-!
# Exact sign cylinder tests determine the switch data

The finite tests include the empty observation and allow arbitrary real
assignments, including impossible ones. The sampled counts generating the
range sequence use only signs up to the specified terminal range.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} {B : ℝ → Ω → ℝ} {C q : ℝ} {s : Finset ℝ}

def cylinder (B : ℝ → Ω → ℝ) (s : Finset ℝ) (y : ℝ → ℝ) :=
  {ω | ∀ x ∈ s, orientation B x ω = y x}

def tests (B : ℝ → Ω → ℝ) (C : ℝ) : Set (Set Ω) :=
  {E | ∃ s : Finset ℝ, (∀ x ∈ s, x ∈ Ioc 0 C) ∧ ∃ y, E = cylinder B s y}

@[instance_reducible] def signData (B : ℝ → Ω → ℝ) (C : ℝ) := MeasurableSpace.generateFrom (tests B C)

theorem signData_mono (B : ℝ → Ω → ℝ) (h : q ≤ C) : signData B q ≤ signData B C := by
  apply MeasurableSpace.generateFrom_mono
  rintro _ ⟨s,hs,y,rfl⟩
  exact ⟨s,fun x hx => ⟨(hs x hx).1,(hs x hx).2.trans h⟩,y,rfl⟩

theorem cylinder_seen (B : ℝ → Ω → ℝ) (hs : ∀ x ∈ s, x ∈ Ioc 0 C) (y : ℝ → ℝ) :
    MeasurableSet[signData B C] (cylinder B s y) :=
  MeasurableSpace.measurableSet_generateFrom ⟨s,hs,y,rfl⟩

theorem sign_cases (B : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    orientation B x ω = -1 ∨ orientation B x ω = 1 := by
  rcases Extrema.mark_cases (track B ω) x with h|h <;> norm_num [orientation,h]

theorem sign_seen (B : ℝ → Ω → ℝ) (hq : q ∈ Ioc 0 C) :
    Measurable[signData B C] (orientation B q) := by
  have ht : MeasurableSet[signData B C] {ω | orientation B q ω = 1} := by
    simpa only [cylinder,Finset.mem_singleton,forall_eq] using
      cylinder_seen B (s := {q}) (C := C) (by simpa using hq) (fun _ => 1)
  have he : orientation B q =
      fun ω => if ω ∈ {w | orientation B q w = 1} then 1 else -1 := by
    funext ω
    rcases sign_cases B q ω with h|h <;> norm_num [h]
  rw [he]
  exact Measurable.ite ht measurable_const measurable_const

theorem tests_pi (B : ℝ → Ω → ℝ) (C : ℝ) : IsPiSystem (tests B C) := by
  rintro _ ⟨s,hs,y,rfl⟩ _ ⟨t,ht,z,rfl⟩ ⟨ω,hy,hz⟩
  refine ⟨s ∪ t,fun x hx => (Finset.mem_union.mp hx).elim (hs x) (ht x),
    fun x => orientation B x ω,?_⟩
  ext w
  constructor
  · rintro ⟨hw,hw'⟩ x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (hw x h).trans (hy x h).symm
    · exact (hw' x h).trans (hz x h).symm
  · intro hw
    exact ⟨fun x h => (hw x (Finset.mem_union_left _ h)).trans (hy x h),
      fun x h => (hw x (Finset.mem_union_right _ h)).trans (hz x h)⟩

private theorem switch_sub_aux (hc : 0 < C)
    (h : ∀ q : Turns.Level C, Measurable[signData B C] (turnsSeen B (Turns.val q) C)) :
    switchData B C ≤ signData B C := by
  let := signData B C
  have hm : Measurable (Turns.observation (turnsSeen B) C) := Measurable.of_eval h
  exact ((sign_seen B (C := C) ⟨hc,le_rfl⟩).prodMk ((Turns.recover_meas C).comp hm)).comap_le

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {X Y : Ω → ℝ}

def CylinderLaw (μ : Measure Ω) (B : ℝ → Ω → ℝ) (C : ℝ) (X Y : Ω → ℝ) : Prop :=
  ∀ s : Finset ℝ, (∀ x ∈ s, x ∈ Ioc 0 C) → ∀ y : ℝ → ℝ,
    (∫ ω in cylinder B s y, X ω ∂μ) = ∫ ω in cylinder B s y, Y ω ∂μ

theorem Process.sign_sub (P : Process μ ℱ B) (C : ℝ) : signData B C ≤ P.history C := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,hs,y,rfl⟩
  have he : cylinder B s y = ⋂ x ∈ s, {ω | orientation B x ω = y x} := by
    ext ω
    simp only [cylinder,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact s.measurableSet_biInter fun x hx =>
    measurableSet_eq_fun ((P.observed x).mono (P.history_mono (hs x hx).2) le_rfl)
      measurable_const

theorem Process.sign_integral (P : Process μ ℱ B) (hX : Integrable X μ) (hY : Integrable Y μ)
    (h : CylinderLaw μ B C X Y) :
    ∀ E, MeasurableSet[signData B C] E → (∫ ω in E, X ω ∂μ) = ∫ ω in E, Y ω ∂μ := by
  have hi : (∫ ω, X ω ∂μ) = ∫ ω, Y ω ∂μ := by
    simpa [cylinder] using h ∅ (by simp) (fun _ => 1)
  have hsub := (P.sign_sub C).trans (P.history_sub C)
  refine MeasurableSpace.induction_on_inter (m := signData B C)
    (C := fun E _ => (∫ ω in E, X ω ∂μ) = ∫ ω in E, Y ω ∂μ)
    rfl (tests_pi B C) (by simp) ?_ ?_ ?_
  · rintro _ ⟨t,ht,y,rfl⟩
    exact h t ht y
  · intro E he ih
    linarith only [hi,ih,integral_add_compl (hsub _ he) hX,integral_add_compl (hsub _ he) hY]
  · intro f hd hm he
    have hf : ∀ i, MeasurableSet (f i) := fun i => hsub _ (hm i)
    rw [integral_iUnion hf hd hX.integrableOn,integral_iUnion hf hd hY.integrableOn]
    exact tsum_congr he

variable [IsProbabilityMeasure μ]

theorem Process.switch_sub_sign (P : Process μ ℱ B) (hc : 0 < C) :
    switchData B C ≤ signData B C := by
  have h : Switch.Chain μ (signData B) (orientation B) :=
    ⟨fun x _ => (P.sign_sub x).trans (P.history_sub x),
     fun _ _ _ h => signData_mono B h,fun _ hx => sign_seen B ⟨hx,le_rfl⟩,
     fun x y hx hy E he => P.sign_chain.parity x y hx hy E (P.sign_sub x _ he)⟩
  exact switch_sub_aux hc fun q => h.count_meas q.property.1 q.property.2

theorem Process.of_cylinders (P : Process μ ℱ B) (hc : 0 < C)
    (hX : Integrable X μ) (hY : Integrable Y μ) (h : CylinderLaw μ B C X Y) :
    ∀ E, MeasurableSet[switchData B C] E → (∫ ω in E, X ω ∂μ) = ∫ ω in E, Y ω ∂μ :=
  fun E he => P.sign_integral hX hY h E (P.switch_sub_sign hc _ he)

assert_kernel_only Process.switch_sub_sign
assert_kernel_only Process.of_cylinders
end TetraStereo.Engine.RingSaddle.Wiener
end
