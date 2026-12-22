module

public import TetraStereo.Engine.RingRotorSplitPoissonProcess

@[expose] public section

/-!
# Reconstruction of the decreasing sequence by rational inversion

A sample of the conditional count process is enough to construct the entire
sequence adapted to the terminal sigma-field. Its law is that of successive
products of independent uniforms multiplied by the top level.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace TetraStereo.Engine.RingSaddle.Clock.Turns

abbrev Level (C : ℝ) := {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ) < C}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {H : ℝ → MeasurableSpace Ω}
  {N : ℝ → ℝ → Ω → ℕ} {C : ℝ}

def val (q : Level C) : ℝ := q.val

theorem val_mono (C : ℝ) : StrictMono (val (C := C)) := by
  intro a b hab
  exact Rat.cast_lt.mpr (show a.val < b.val from hab)

def observation (N : ℝ → ℝ → Ω → ℕ) (C : ℝ) (ω : Ω) (q : Level C) := N (val q) C ω
def reference (C : ℝ) (x : Path) (q : Level C) := count 1 (val q / C) x
def recover (C : ℝ) (z : Level C → ℕ) (n : ℕ) : ℝ :=
  ⨆ q : Level C, if n < z q then val q else 0
def sequence (N : ℝ → ℝ → Ω → ℕ) (C : ℝ) := recover C ∘ observation N C

@[fun_prop] theorem reference_meas (C : ℝ) : Measurable (reference C) :=
  Measurable.of_eval fun _ => count_meas _ _

@[fun_prop] theorem recover_meas (C : ℝ) : Measurable (recover C) := by
  apply Measurable.of_eval
  intro n
  apply Measurable.iSup
  intro q
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply q))
    measurable_const measurable_const

theorem levels_nonempty (hc : 0 < C) : Nonempty (Level C) := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hc
  exact ⟨q,hq,hq'⟩

theorem recover_bdd (hc : 0 < C) (z : Level C → ℕ) (n : ℕ) :
    BddAbove (range (fun q : Level C => if n < z q then val q else 0)) := by
  refine ⟨C,?_⟩
  rintro _ ⟨q,rfl⟩
  change (if n < z q then val q else 0) ≤ C
  split
  · exact q.property.2.le
  · exact hc.le

theorem recover_le (hc : 0 < C) {z : Level C → ℕ} {n : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (he : ∀ q : Level C, n < z q → val q ≤ y) :
    recover C z n ≤ y := by
  have := levels_nonempty hc
  apply ciSup_le
  intro q
  split
  · exact he q ‹_›
  · exact hy

theorem le_recover (hc : 0 < C) {z : Level C → ℕ} {n : ℕ} {q : Level C}
    (he : n < z q) : val q ≤ recover C z n := by
  simpa only [ite_eq_left he] using! le_ciSup (recover_bdd hc z n) q

theorem recover_nonneg (hc : 0 < C) (z : Level C → ℕ) (n : ℕ) : 0 ≤ recover C z n := by
  obtain ⟨q⟩ := levels_nonempty hc
  refine le_trans ?_ (le_ciSup (recover_bdd hc z n) q)
  split
  · exact q.property.1.le
  · exact le_rfl

theorem eq_recover (hc : 0 < C) {z : Level C → ℕ} {n : ℕ} {y : ℝ}
    (hy : 0 < y) (hy' : y ≤ C) (he : ∀ q : Level C, n < z q → val q ≤ y)
    (hf : ∀ q : Level C, val q < y → n < z q) : recover C z n = y := by
  refine le_antisymm (recover_le hc hy.le he) (le_of_not_gt fun hn => ?_)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
  let a : Level C := ⟨q,(recover_nonneg hc z n).trans_lt hq,hq'.trans_le hy'⟩
  exact hq.not_ge (le_recover hc (hf a hq'))

theorem recover_reference (hc : 0 < C) {x : Path} (h : Valid 1 x) (n : ℕ) :
    recover C (reference C x) n = C * x n := by
  have hn (q : Level C) : n < reference C x q ↔ val q < C * x n := by
    have hq := div_pos (show 0 < val q from q.property.1) hc
    have hh := Set.ext_iff.mp (h.exact_count one_pos hq) n
    simpa only [mem_ofPred_eq,mul_one,div_lt_iff₀ hc,Finset.mem_coe,
      Finset.mem_range,reference,mul_comm C] using hh.symm
  exact eq_recover hc (mul_pos hc (h.positive n))
    (mul_le_of_le_one_right hc.le ((h.ordered.antitone (Nat.zero_le n)).trans h.below.le))
    (fun q hq => ((hn q).mp hq).le) (fun q => (hn q).mpr)

namespace Process

theorem observation_meas (h : Process μ H N) (C : ℝ) :
    Measurable[H C] (observation N C) :=
  @Measurable.of_eval _ _ _ (H C) _ _ fun q => h.meas q.property.1 q.property.2

theorem observation_orig (h : Process μ H N) (hc : 0 < C) :
    Measurable (observation N C) := (h.observation_meas C).mono (h.sub C hc) le_rfl

theorem sequence_meas (h : Process μ H N) (C : ℝ) :
    Measurable[H C] (sequence N C) :=
  (recover_meas C).comp (h.observation_meas C)

theorem sequence_orig (h : Process μ H N) (hc : 0 < C) :
    Measurable (sequence N C) := (h.sequence_meas C).mono (h.sub C hc) le_rfl

variable [IsProbabilityMeasure μ]

theorem observation_law (h : Process μ H N) (hc : 0 < C) :
    μ.map (observation N C) = iid.map (reference C ∘ product 1) := by
  let P := fun I : Finset (Level C) => (iid.map (reference C ∘ product 1)).map
    (I.restrict (π := fun _ => ℕ))
  have (I : Finset (Level C)) : IsFiniteMeasure (P I) := by unfold P; infer_instance
  refine IsProjectiveLimit.unique (α := fun _ : Level C => ℕ) (P := P) ?_ (fun _ => rfl)
  intro I
  unfold P
  have hm := (reference_meas C).comp (product_meas 1)
  have hr := I.measurable_restrict (X := fun _ => ℕ)
  rw [Measure.map_map hr (h.observation_orig hc),Measure.map_map hr hm]
  apply Measure.ext_of_singleton
  intro v
  let f (q : Level C) := if hq : q ∈ I then v ⟨q,hq⟩ else 0
  have he (z : Level C → ℕ) : I.restrict z = v ↔ ∀ q ∈ I, z q = f q := by
    constructor
    · intro hh q hq
      simp only [f,dite_eq_left hq]
      exact congrFun hh ⟨q,hq⟩
    · intro hh
      funext q
      simpa only [f,dite_eq_left q.property] using! hh q.val q.property
  rw [Measure.map_apply (hr.comp (h.observation_orig hc)) (measurableSet_singleton v),
    Measure.map_apply (hr.comp hm) (measurableSet_singleton v),← measureReal_eq_measureReal_iff]
  have hh := h.finite_law (val_mono C) f I C 0 (fun q _ => q.property)
  simp only [preimage,Function.comp_apply,mem_singleton_iff,he,report,mem_ofPred_eq,
    observation,reference,Nat.add_zero] at hh ⊢
  exact hh

theorem sequence_law (h : Process μ H N) (hc : 0 < C) :
    μ.map (sequence N C) = iid.map (product C) := by
  rw [sequence,← Measure.map_map (recover_meas C) (h.observation_orig hc),
    h.observation_law hc, Measure.map_map (recover_meas C)
      ((reference_meas C).comp (product_meas 1))]
  apply Measure.map_congr
  filter_upwards [(product_restart 1).valid one_pos] with w hw
  funext n
  simp only [Function.comp_apply,recover_reference hc hw,product,one_mul]

theorem grow_map {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {r : Ω' → Path} (hr : Measurable r) (C : ℝ) :
    (restartMeasure ν).map (grow C r) =
      (restartMeasure (ν.map r)).map (grow C (id : Path → Path)) := by
  have hm : Measurable (grow C (id : Path → Path)) := by
    apply Measurable.of_eval
    rintro (_|i)
    · exact measurable_fst.mul measurable_const
    · exact measurable_fst.mul ((measurable_pi_apply i).comp measurable_snd)
  have hp := Measure.map_prod_map uniform ν measurable_id hr
  rw [Measure.map_id] at hp
  change (uniform.prod ν).map _ = (uniform.prod (ν.map r)).map _
  rw [hp,Measure.map_map hm (measurable_id.prodMap hr)]
  rfl

/-- The rational inversion of the counts realizes the uniform restart
clock at every fixed positive terminal range. -/
theorem restart (h : Process μ H N) (hc : 0 < C) :
    Restart μ (H C) C (sequence N C) := by
  refine ⟨h.sub C hc,h.sequence_meas C,Eventually.of_forall (fun ω n => ?_),?_⟩
  · exact pow_le_pow_left₀ (recover_nonneg hc (observation N C ω) n)
      (recover_le hc hc.le (fun q _ => q.property.2.le)) _
  · unfold restartLaw
    rw [grow_map (h.sequence_orig hc),h.sequence_law hc,← grow_map (product_meas C)]
    exact (product_restart C).law

end Process
assert_kernel_only recover_meas
assert_kernel_only recover_reference
assert_kernel_only Process.observation_law
assert_kernel_only Process.sequence_law
assert_kernel_only Process.restart
end TetraStereo.Engine.RingSaddle.Clock.Turns
end
