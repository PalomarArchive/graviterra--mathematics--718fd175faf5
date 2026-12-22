module

public import TetraStereo.Engine.RingRotorSplitPoissonMesh
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-! # A concrete uniform product realization of the restart law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace TetraStereo.Engine.RingSaddle.Clock.Turns

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)
instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform]

def iid : Measure Path := Measure.infinitePi fun _ : ℕ => uniform
instance iid_prob : IsProbabilityMeasure iid := by unfold iid; infer_instance

def insertFirst (w : ℝ × Path) : Path := prepend w.1 w.2

@[fun_prop] theorem insertFirst_meas : Measurable insertFirst := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

theorem iid_fresh : (uniform.prod iid).map insertFirst = iid := by
  unfold iid
  apply Measure.eq_infinitePi
  intro s t ht
  let u := s.preimage Nat.succ Nat.succ_injective.injOn
  have hu (i : ℕ) : i ∈ u ↔ i+1 ∈ s := Finset.mem_preimage
  have he : u.image Nat.succ = s.erase 0 := by
    ext i
    cases i <;> simp [hu]
  have hv : insertFirst ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        (Set.pi (↑u) fun i => t (i+1)) := by
    ext p
    change (∀ i ∈ s, insertFirst p i ∈ t i) ↔
      p.1 ∈ (if 0 ∈ s then t 0 else Set.univ) ∧ ∀ i ∈ u, p.2 i ∈ t (i+1)
    constructor
    · intro h
      refine ⟨?_,fun i hi => h (i+1) ((hu i).mp hi)⟩
      split
      · exact h _ ‹0 ∈ s›
      · exact mem_univ _
    · rintro ⟨h,k⟩ (_|i) hi
      · rw [ite_eq_left hi] at h
        exact h
      · exact k i ((hu i).mpr hi)
  rw [Measure.map_apply insertFirst_meas (MeasurableSet.pi (Finset.countable_toSet s)
    (fun i hi => ht i hi)), hv, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i hi => ht (i+1) ((hu i).mp hi))]
  have ht' := Finset.prod_image (s := u) (f := fun i => uniform (t i))
    Nat.succ_injective.injOn
  rw [he] at ht'
  rw [← ht']
  split
  · exact Finset.mul_prod_erase s (fun i => uniform (t i)) ‹0 ∈ s›
  · rw [Finset.erase_eq_of_notMem ‹0 ∉ s›, measure_univ, one_mul]

def product (C : ℝ) (w : Path) (i : ℕ) := C * ∏ j ∈ Finset.range (i+1), w j

@[fun_prop] theorem product_meas (C : ℝ) : Measurable (product C) := by
  unfold product
  fun_prop

theorem product_grow (C : ℝ) : product C ∘ insertFirst = grow C (product C) := by
  funext w i
  cases i with
  | zero => simp [product,insertFirst,prepend,grow,mul_comm]
  | succ i =>
    simp only [Function.comp_apply,product,Finset.prod_range_succ' _ (i+1),insertFirst,
      prepend,grow]
    ring

theorem product_restart (C : ℝ) : Restart iid inferInstance C (product C) := by
  refine ⟨le_rfl,product_meas _,?_,?_⟩
  · have h : ∀ᵐ w ∂iid, ∀ i, w i ∈ Ioc (0:ℝ) 1 := by
      apply ae_all_iff.mpr
      intro i
      apply ae_of_ae_map (μ := iid) (f := fun w : Path => w i) (measurable_pi_apply i).aemeasurable
        (p := fun y => y ∈ Ioc (0:ℝ) 1)
      rw [iid,Measure.infinitePi_map_eval]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [h] with w hw
    intro i
    have hp := Finset.prod_nonneg (s := Finset.range (i+1)) (fun j _ => (hw j).1.le)
    have hq := Finset.prod_le_one₀ (s := Finset.range (i+1))
      (fun j _ => (hw j).1.le) (fun j _ => (hw j).2)
    rw [product,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hp hq)
  · unfold restartLaw
    conv_lhs => rw [← iid_fresh,Measure.map_map (product_meas _) insertFirst_meas,product_grow]
    rfl

assert_kernel_only iid_fresh
assert_kernel_only product_meas
assert_kernel_only product_grow
assert_kernel_only product_restart
end TetraStereo.Engine.RingSaddle.Clock.Turns
end
