module

public import TetraStereo.Engine.RingRotorSplitExitInfo

@[expose] public section

/-! # The deterministic comparison with one constant for all precisions -/

set_option autoImplicit false
noncomputable section
open Real
namespace TetraStereo.Engine.RingSaddle.SplitExit

/-- For every bounded chronological list of logarithmic ratios, one constant
works at every positive log precision and every nonempty length. -/
theorem comparison {a L K : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (xs : List ℝ) (hne : xs ≠ []) (hb : ∀ z ∈ xs, |z| ≤ K) :
    let C := envelope a K
    let J := Bridge.info a (exp (-(2*L))) (xs.map exp)
    let W := Bridge.barrier (exp (-(2*L))) (xs.map exp)
    W / (C * xs.length) ≤ J ∧ J ≤ C * xs.length * W := by
  have hc := envelope_one a K
  have hh := Bridge.sandwich ha (exp_pos (-(2*L))) hc (xs.map exp) (by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact ⟨(exp_pos z).le, step_control (x := fun _ => z) ha hL (fun _ => hb z hz)
      1 1 z (by simp [word])⟩)
  rw [List.length_map,mul_comm (xs.length:ℝ) (envelope a K)] at hh
  have hp : 0 < envelope a K := zero_lt_one.trans_le hc
  have hn := List.length_pos_iff.mpr hne
  exact ⟨(div_le_iff₀' (by positivity : 0 < envelope a K * xs.length)).mpr hh.2,hh.1⟩

assert_kernel_only comparison
end TetraStereo.Engine.RingSaddle.SplitExit
