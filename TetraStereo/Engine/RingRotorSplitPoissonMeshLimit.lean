module

public import TetraStereo.Engine.RingRotorSplitPoissonMeshError

@[expose] public section

/-!
# Exact pathwise limit of the discounted sign-grid likelihood

No nesting or avoidance of switch points is assumed. The bound by one
for each grid does not depend on the number of switches.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener.GridWeight
open Extrema

def limit (k : ℝ) (f : ℝ → ℝ) (c d : ℝ) :=
  factor k d / factor k c * ∏ᶠ t ∈ turns f c d, factor k t

variable {f : ℝ → ℝ} {k c d : ℝ}

theorem exp_turnSum (h : Extrema.Path f) (hc : 0 < c) (hcd : c ≤ d) (hk : 0 < k) :
    exp (turnSum k f c d) = ∏ᶠ t ∈ turns f c d, factor k t := by
  have hf := h.turns_finite hc hcd
  rw [turnSum, finsum_mem_eq_finite_toFinset_sum _ hf, finprod_mem_eq_finite_toFinset_prod _ hf,
    Real.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro i hi
  exact Real.exp_log (factor_pos hk (hf.mem_toFinset.mp hi).2.1)

theorem mesh_limit {ι : Type*} {l : Filter ι} {n : ι → ℕ} {r : ι → ℕ → ℝ}
    (h : Extrema.Path f) (hk : 0 < k) (hc : 0 < c) (hcd : c ≤ d)
    (hr : ∀ᶠ i in l, r i 0 = c ∧ r i (n i) = d ∧ ∀ j < n i, r i j < r i (j+1))
    (hs : ∀ δ > 0, ∀ᶠ i in l, ∀ j < n i, r i (j+1)-r i j < δ) :
    Tendsto (fun i => weight k (r i) (signs f (r i)) (n i)) l (𝓝 (limit k f c d)) := by
  have hh : Tendsto (fun i => log (weight k (r i) (signs f (r i)) (n i))) l
      (𝓝 (log (factor k d) - log (factor k c) + turnSum k f c d)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    let M := d-c + ((turns f c d).ncard : ℝ)
    have hm : 0 ≤ M := add_nonneg (sub_nonneg.mpr hcd) (by positivity)
    have hp : 0 < ε/(M+1) := by positivity
    obtain ⟨δ,hδ,ha⟩ := mesh_error h hk hc hcd hp
    filter_upwards [hr,hs δ hδ] with i hi hmesh
    rw [Real.dist_eq]
    refine (ha _ _ hi.1 hi.2.1 hi.2.2 hmesh).trans_lt ?_
    calc
      _ < ε/(M+1) * (M+1) := mul_lt_mul_of_pos_left (lt_add_one M) hp
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have ht := (Real.continuous_exp.tendsto _).comp hh
  rw [exp_add,exp_sub,exp_log (factor_pos hk (hc.trans_le hcd)),
    exp_log (factor_pos hk hc),exp_turnSum h hc hcd hk] at ht
  apply ht.congr'
  filter_upwards [hr] with i hi
  exact Real.exp_log (weight_mem hk (hi.1.symm ▸ hc) hi.2.2 _).1

/-- The grid numbered n has n+1 positive-length cells when c < d. -/
def grid (c d : ℝ) (n i : ℕ) := c + (d-c)*(i:ℝ)/((n:ℝ)+1)

@[simp] theorem grid_zero (c d : ℝ) (n : ℕ) : grid c d n 0 = c := by simp [grid]

@[simp] theorem grid_end (c d : ℝ) (n : ℕ) : grid c d n (n+1) = d := by
  unfold grid
  rw [Nat.cast_add,Nat.cast_one,mul_div_cancel_right₀ _ (by positivity)]
  ring

theorem grid_diff (c d : ℝ) (n i : ℕ) :
    grid c d n (i+1) - grid c d n i = (d-c)/((n:ℝ)+1) := by
  unfold grid
  push_cast
  ring

theorem grid_lt (hcd : c < d) (n i : ℕ) : grid c d n i < grid c d n (i+1) := by
  rw [← sub_pos,grid_diff]
  exact div_pos (sub_pos.mpr hcd) (by positivity)

theorem grid_weight_mem (hk : 0 < k) (hc : 0 < c) (hcd : c < d)
    (n : ℕ) (Y : ℕ → ℝ) : weight k (grid c d n) Y (n+1) ∈ Ioc (0:ℝ) 1 :=
  weight_mem hk (by simpa) (fun j _ => grid_lt hcd n j) Y

theorem grid_small (c d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ j : ℕ, grid c d n (j+1) - grid c d n j < δ := by
  have hh : Tendsto (fun n : ℕ => (d-c)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (lt_add_one (n:ℝ)).le)
      tendsto_natCast_atTop_atTop)
  filter_upwards [hh.eventually (gt_mem_nhds hδ)] with n hn
  intro j
  rw [grid_diff]
  exact hn

theorem grid_limit (h : Extrema.Path f) (hk : 0 < k) (hc : 0 < c) (hcd : c < d) :
    Tendsto (fun n => weight k (grid c d n) (signs f (grid c d n)) (n+1))
      atTop (𝓝 (limit k f c d)) :=
  mesh_limit (n := fun n => n+1) (r := grid c d) h hk hc hcd.le
    (Eventually.of_forall fun n => ⟨grid_zero c d n, grid_end c d n, fun j _ => grid_lt hcd n j⟩)
    (fun _ hδ => (grid_small c d hδ).mono fun _ hh j _ => hh j)

assert_kernel_only mesh_limit
assert_kernel_only grid_weight_mem
assert_kernel_only grid_limit
end TetraStereo.Engine.RingSaddle.Wiener.GridWeight
end
