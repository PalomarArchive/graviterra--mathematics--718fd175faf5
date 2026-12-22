module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorStreamRead

@[expose] public section

/-!
# One decoder for every amplitude on one common full-measure set
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.GaussianBound

open MeasureTheory ProbabilityTheory


open Filter Finset
open scoped Topology

variable {ι : Type*} (j : ℕ → ι) (h : ℕ → ℝ)

private lemma centered_add (w u : ι → ℝ) (z : ℝ)
    (h₁ : ∀ k, u (j k) = h k * z + w (j k)) {n : ℕ} (he : 0 < energy h n) :
    centered j h n u = z + centered j h n w := by
  have H : score j h n u = z + score j h n w := by
    calc
      _ = ∑ k ∈ range n, ((energy h n)⁻¹ * z * h k ^ 2 +
            ((energy h n)⁻¹ * h k) * w (j k)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [h₁]
        ring
      _ = _ := by
        rw [sum_add_distrib, ← Finset.mul_sum]
        change (energy h n)⁻¹ * z * energy h n + score j h n w = _
        rw [mul_right_comm, inv_mul_cancel₀ he.ne', one_mul]
  unfold centered
  rw [H, add_sub_assoc]


/-- The null exception is independent of the unknown amplitude. Measurements
outside the selected subsequence can take arbitrary values. -/
theorem amplitude (hj : Function.Injective j) (hd : ¬ Summable fun n => h n ^ 2) :
    ∃ D : (ι → ℝ) → ℝ, Measurable D ∧
      ∀ᵐ w ∂white ι, ∀ (z : ℝ) (u : ι → ℝ), (∀ k, u (j k) = h k * z + w (j k)) → D u = z := by
  obtain ⟨p,hp,ht⟩ := (centered_tendsto j h hj hd).exists_seq_tendsto_ae
  refine ⟨fun w => limUnder atTop (fun n => centered j h (p n) w), ?_, ?_⟩
  · have hm (n : ℕ) : Measurable (centered j h n) := by
      unfold centered score
      fun_prop
    exact (StronglyMeasurable.limUnder (l := atTop) (f := fun n => centered j h (p n))
      (fun n => (hm (p n)).stronglyMeasurable)).measurable
  · filter_upwards [ht] with w hw
    intro z u hu
    refine Tendsto.limUnder_eq ?_
    have hs := hw.const_add z
    rw [add_zero] at hs
    apply hs.congr'
    filter_upwards [((high_energy h hd).comp hp.tendsto_atTop).eventually
      (eventually_gt_atTop 0)] with n hn
    exact (centered_add j h w u z hu hn).symm

assert_kernel_only amplitude

end TetraStereo.Engine.RingSaddle.GaussianBound
end
