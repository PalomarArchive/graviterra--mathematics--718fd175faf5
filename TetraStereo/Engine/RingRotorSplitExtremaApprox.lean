module

public import TetraStereo.Engine.RingRotorSplitExtremaMesh
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Recovery of fixed observations from uniform grids

The lower grid approximation works at both ends and at actual turns,
since the incoming mark is constant immediately to the left.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

theorem approx_grid {c d : ℝ} (hc : 0 < c) (hd : c < d) :
    ∃ j : ℕ → ℝ → ℕ, (∀ n x, j n x ≤ n+1) ∧
      ∀ x ∈ Icc c d, ∀ f, Extrema.Path f → ∀ᶠ n in atTop,
        Extrema.mark f (c + (d-c) * (j n x : ℝ) / ((n:ℝ)+1)) = Extrema.mark f x := by
  let a := fun x => (x-c)/(d-c)
  let j := fun (n : ℕ) x => min ⌊a x * ((n:ℝ)+1)⌋₊ (n+1)
  refine ⟨j,fun _ _ => min_le_right _ _,?_⟩
  intro x hx f hf
  have hd' := sub_pos.mpr hd
  have h₀ : 0 ≤ a x := div_nonneg (sub_nonneg.mpr hx.1) hd'.le
  have h₁ : a x ≤ 1 := (div_le_one hd').mpr (sub_le_sub_right hx.2 _)
  have he (n : ℕ) : j n x = ⌊a x * ((n:ℝ)+1)⌋₊ := by
    apply min_eq_left
    have h : (⌊a x * ((n:ℝ)+1)⌋₊ : ℝ) ≤ (n:ℝ)+1 :=
      (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) h₁)
    exact_mod_cast h
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hl := (((tendsto_nat_floor_mul_div_atTop h₀).comp ht).const_mul (d-c)).const_add c
  have hy : c + (d-c) * a x = x := by
    unfold a
    rw [mul_div_cancel₀ _ hd'.ne']
    ring
  rw [hy] at hl
  obtain ⟨l,hx',hv⟩ := hf.mark_left_interval (hc.trans_le hx.1)
  filter_upwards [hl.eventually (lt_mem_nhds hx')] with n hn
  rw [he,mul_div_assoc]
  refine hv _ ⟨hn,?_⟩
  apply le_trans _ hy.le
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hd'.le
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))

assert_kernel_only approx_grid
end TetraStereo.Engine.RingSaddle.Wiener
end
