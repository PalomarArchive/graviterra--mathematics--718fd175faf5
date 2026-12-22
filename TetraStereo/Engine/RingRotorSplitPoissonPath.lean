module

public import TetraStereo.Engine.RingRotorSplitPoisson

@[expose] public section

/-!
# Path properties of the restart process

Almost every restart sequence is strictly decreasing in (0,C), with limit zero.
Its number of terms strictly above a positive level is finite. The count and
rescaled renewal sequence are measurable, with a joint product law.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Clock
namespace Turns
open scoped Classical

def count (C t : ℝ) (x : Path) : ℕ :=
  if h : ∃ n, x n ≤ t*C then Nat.find h else 0

def renewal (C t : ℝ) (x : Path) := after t (count C t x) x

structure Valid (C : ℝ) (x : Path) : Prop where
  below : x 0 < C
  positive : ∀ n, 0 < x n
  ordered : StrictAnti x
  decay : Tendsto x atTop (𝓝 0)

variable {x : Path} {C t u : ℝ} {n : ℕ}

theorem block_iff (hx : ∃ i, x i ≤ t*C) : x ∈ block C t n ↔ count C t x = n := by
  rw [count,dite_eq_left hx]
  constructor
  · intro h
    exact le_antisymm (Nat.find_min' hx h.2)
      (le_of_not_gt fun he => (h.1 _ he).not_ge (Nat.find_spec hx))
  · rintro rfl
    exact ⟨fun _ hi => lt_of_not_ge (Nat.find_min hx hi),Nat.find_spec hx⟩

@[fun_prop] theorem count_meas (C t : ℝ) : Measurable (count C t) := by
  apply measurable_to_countable'
  intro n
  have he : count C t ⁻¹' {n} =
      block C t n ∪ ((⋂ i, {x : Path | t*C < x i}) ∩ {x | (0:ℕ) = n}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_iInter,mem_ofPred_eq]
    by_cases hx : ∃ i, x i ≤ t*C
    · rw [block_iff hx]
      obtain ⟨i,hi⟩ := hx
      exact or_iff_left (fun h => (h.1 i).not_ge hi) |>.symm
    · rw [count,dite_eq_right hx]
      push Not at hx
      simp [block,hx,(hx n).not_ge]
  rw [he]
  exact (block_meas C t n).union ((MeasurableSet.iInter (fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i))).inter (by simp))

@[fun_prop] theorem renewal_meas (C t : ℝ) : Measurable (renewal C t) := by
  have hm : Measurable (fun p : ℕ × Path => after t p.1 p.2) := by
    exact measurable_from_prod_countable_right (fun n => after_meas t n)
  exact hm.comp ((count_meas C t).prodMk measurable_id)

namespace Valid
variable (h : Valid C x)
include h

theorem hits (hc : 0 < C) (ht : 0 < t) : ∃ i, x i ≤ t*C :=
  (h.decay.eventually (ge_mem_nhds (mul_pos ht hc))).exists

theorem at_count (hc : 0 < C) (ht : 0 < t) :
    x ∈ block C t (count C t x) := (block_iff (h.hits hc ht)).mpr rfl

theorem exact_count (hc : 0 < C) (ht : 0 < t) :
    {i | t*C < x i} = ↑(Finset.range (count C t x)) := by
  ext i
  simp only [mem_ofPred_eq,Finset.mem_coe,Finset.mem_range]
  have hb := h.at_count hc ht
  exact ⟨fun hi => lt_of_not_ge (fun he => hi.not_ge ((h.ordered.antitone he).trans hb.2)),
    hb.1 i⟩

theorem one (hc : 0 < C) : count C 1 x = 0 := by
  rw [← block_iff (h.hits hc one_pos)]
  exact ⟨fun i hi => by omega,by simpa using h.below.le⟩

theorem tail_decay (t : ℝ) : Tendsto (renewal C t x) atTop (𝓝 0) := by
  have hi : Tendsto (fun i => count C t x + i) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat (count C t x)
  have ht := (h.decay.comp hi).div_const t
  rw [zero_div] at ht
  exact ht

theorem count_mul (hc : 0 < C) (ht : 0 < t) (hu : 0 < u) (hu' : u ≤ 1) :
    count C (t*u) x = count C t x + count C u (renewal C t x) := by
  have hn := h.at_count hc ht
  have hm := (block_iff (C := C) (t := u) (x := renewal C t x)
    ((h.tail_decay t).eventually (ge_mem_nhds (mul_pos hu hc))).exists).mpr rfl
  rw [← block_iff (h.hits hc (mul_pos ht hu))]
  constructor
  · intro i hi
    by_cases he : i < count C t x
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.le hu') hc.le)
        (hn.1 _ he)
    have hl := hm.1 (i-count C t x) (by omega)
    simp only [renewal,after,Nat.add_sub_of_le (not_lt.mp he),lt_div_iff₀ ht] at hl
    convert hl using 1
    ring
  · have hl := hm.2
    change x (count C t x + count C u (renewal C t x))/t ≤ u*C at hl
    rw [div_le_iff₀ ht] at hl
    convert hl using 1
    ring

end Valid
end Turns

open Turns
namespace Restart

variable {Ω : Type*} {G : MeasurableSpace Ω} [MeasurableSpace Ω]
  {μ : Measure Ω} {r : Ω → Path} {C t : ℝ} [IsProbabilityMeasure μ]

theorem ae_transfer (h : Restart μ G C r) {p : Path → Prop} (hp : MeasurableSet {x | p x})
    (he : ∀ u ∈ Ioo (0:ℝ) 1, ∀ᵐ ω ∂μ, p (grow C r (u,ω))) :
    ∀ᵐ ω ∂μ, p (r ω) := by
  rw [← ae_map_iff h.orig.aemeasurable hp,show μ.map r = _ from h.law,
    ae_map_iff h.image.aemeasurable hp,restartMeasure,
    Measure.ae_prod_iff_ae_ae (p := fun z => p (grow C r z)) (hp.preimage h.image),← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono he

theorem valid (h : Restart μ G C r) (hc : 0 < C) :
    ∀ᵐ ω ∂μ, Valid C (r ω) := by
  have ht (i : ℕ) : ∀ᵐ ω ∂μ, 0 < r ω i ∧ r ω i < prepend C (r ω) i := by
    induction i with
    | zero =>
      apply h.ae_transfer (p := fun x => 0 < x 0 ∧ x 0 < prepend C x 0)
        ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
          (measurableSet_lt (measurable_pi_apply 0) measurable_const))
      intro u hu
      exact Eventually.of_forall fun _ => ⟨mul_pos hu.1 hc,mul_lt_of_lt_one_left hc hu.2⟩
    | succ i ih =>
      apply h.ae_transfer (p := fun x => 0 < x (i+1) ∧ x (i+1) < prepend C x (i+1))
        ((measurableSet_lt measurable_const (measurable_pi_apply (i+1))).inter
          (measurableSet_lt (measurable_pi_apply (i+1)) (measurable_pi_apply i)))
      intro u hu
      exact ih.mono fun _ hr => ⟨mul_pos hu.1 hr.1,mul_lt_mul_of_pos_left hr.2 hu.1⟩
  filter_upwards [ae_all_iff.mpr ht, h.sums (Or.inl rfl)] with ω hω hr
  refine ⟨(hω 0).2,fun i => (hω i).1,strictAnti_nat_of_succ_lt (fun i => (hω (i+1)).2),?_⟩
  have hh := hr.summable.tendsto_atTop_zero.sqrt
  simpa [Real.sqrt_sq (hω _).1.le] using hh

theorem count_joint (h : Restart μ G C r) (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    (n : ℕ) {U : Set Path} (hU : MeasurableSet U) :
    μ.real {ω | count C t (r ω) = n ∧ renewal C t (r ω) ∈ U} =
      mass t n * μ.real (r ⁻¹' U) := by
  rw [← h.regeneration hc ht ht' n hU]
  apply measureReal_congr
  filter_upwards [h.valid hc] with ω hω
  change (count C t (r ω) = n ∧ renewal C t (r ω) ∈ U) ↔ r ω ∈ joint C t n U
  simp only [mem_preimage,joint,mem_inter_iff,block_iff (hω.hits hc ht),renewal]
  exact and_congr_right fun he => by rw [he]

theorem count_law (h : Restart μ G C r) (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    (n : ℕ) : μ.real {ω | count C t (r ω) = n} = mass t n := by
  simpa using h.count_joint hc ht ht' n MeasurableSet.univ

end Restart
assert_kernel_only Turns.count_meas
assert_kernel_only Turns.renewal_meas
assert_kernel_only Turns.Valid.exact_count
assert_kernel_only Turns.Valid.one
assert_kernel_only Turns.Valid.count_mul
assert_kernel_only Restart.valid
assert_kernel_only Restart.count_joint
assert_kernel_only Restart.count_law
end TetraStereo.Engine.RingSaddle.Clock
end
