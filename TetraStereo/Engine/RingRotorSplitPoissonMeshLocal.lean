module

public import TetraStereo.Engine.RingRotorSplitPoissonMeshRatio

@[expose] public section

/-!
# Local errors for discounted sign samples

The normalized no-change log weight is uniformly little-o of the cell
length away from zero. At a turn, the normalized change weight tends to
the factor of that turn, including when the turn is at the left endpoint.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener.GridWeight

variable {k x y z c d ε r : ℝ}

theorem between_pos (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < between k x y z := by unfold between; positivity

theorem between_center (hk : 0 < k) (hr : 0 < r) : between k r r r = factor k r := by
  have hs := sinh_pos_iff.mpr (mul_pos hk hr)
  unfold between factor
  field_simp
  ring

theorem flip_log (hk : 0 < k) (hr : 0 < r) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, 0 < x → r ∈ Ico x y → y-x < δ →
      |log (flip k x y * factor k x / factor k y) - log (factor k r)| ≤ ε := by
  let H := fun p : ℝ × ℝ × ℝ => log (between k p.1 p.2.1 p.2.2)
  have hc : ContinuousAt H (r,r,r) := by
    refine ContinuousAt.log ?_ (between_pos hk hr hr hr).ne'
    unfold between
    have h₁ : r+r ≠ 0 := by positivity
    have h₂ : sinh (k*r)*sinh (k*r) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  obtain ⟨δ,hδ,hm⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨δ,hδ,?_⟩
  intro x y hx hxy hd
  obtain ⟨z,hz,h⟩ := flip_between hk hx (hxy.1.trans_lt hxy.2)
  have hh : dist (x,y,z) (r,r,r) < δ := by
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    have := hxy.1
    have := hxy.2
    have := hz.1
    have := hz.2
    constructor
    · constructor <;> linarith
    · constructor <;> constructor <;> linarith
  have ht := hm hh
  simp only [H,Real.dist_eq,between_center hk hr] at ht
  rw [h]
  exact ht.le

theorem flip_pos (hk : 0 < k) (hx : 0 < x) (hxy : x < y) : 0 < flip k x y := by
  obtain ⟨z,hz,hh⟩ := flip_between hk hx hxy
  have hy := hx.trans hxy
  have hp := (between_pos hk hx hy (hx.trans hz.1)).trans_eq hh.symm
  rw [lt_div_iff₀ (factor_pos hk hy),zero_mul] at hp
  exact pos_of_mul_pos_left hp (factor_pos hk hx).le

theorem same_pos (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) : 0 < same k x y := by
  unfold same
  positivity

private theorem log_ratio_le {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ η) (hb' : b ≤ η) : |log ((1+a)/(1+b))| ≤ η := by
  have h₁ : 0 ≤ log (1+a) := log_nonneg (by linarith)
  have h₂ : 0 ≤ log (1+b) := log_nonneg (by linarith)
  have h₃ := log_le_sub_one_of_pos (by positivity : 0 < 1+a)
  have h₄ := log_le_sub_one_of_pos (by positivity : 0 < 1+b)
  rw [log_div (by positivity) (by positivity)]
  exact abs_le.mpr (by constructor <;> linarith)

theorem same_log (hk : 0 < k) (hc : 0 < c) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, c ≤ x → x < y → y-x < δ →
      |log (same k x y * factor k x / factor k y)| ≤ ε*(y-x) := by
  have h₀ := sinh_pos_iff.mpr (mul_pos hk hc)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), k*sinh (k*t) < ε * sinh (k*c)^2 := by
    have ht : Tendsto (fun t => k*sinh (k*t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous (fun t : ℝ => k*sinh (k*t))).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ,hδ,hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  refine ⟨min δ (ε * (2*c*c)), lt_min hδ (by positivity),?_⟩
  intro x y hx hxy hv
  have hp := hc.trans_le hx
  have hq := hp.trans hxy
  have hd := sub_pos.mpr hxy
  rw [same_ratio hk hp hq]
  apply log_ratio_le (div_nonneg (sub_nonneg.mpr (one_le_cosh _)) (by positivity))
    (by positivity)
  · obtain ⟨z,hz,hhz⟩ := exists_hasDerivAt_eq_slope (fun t => cosh (k*t))
      (fun t => k*sinh (k*t)) hd (by fun_prop) (fun t _ => by
        simpa only [mul_one,mul_comm] using ((hasDerivAt_id' t).const_mul k).cosh)
    rw [sub_zero,mul_zero,cosh_zero,eq_div_iff hd.ne'] at hhz
    have hz' : k*sinh (k*z) < ε*sinh (k*c)^2 :=
      hm ⟨hz.1,hz.2.trans (lt_min_iff.mp hv).1⟩
    have hn : sinh (k*c)^2 ≤ sinh (k*x)*sinh (k*y) := by
      rw [sq]
      exact mul_le_mul (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hx hk.le))
        (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (hx.trans hxy.le) hk.le))
        h₀.le (by positivity)
    rw [← hhz,div_le_iff₀ (by positivity),mul_right_comm ε]
    exact mul_le_mul_of_nonneg_right
      (hz'.le.trans (mul_le_mul_of_nonneg_left hn he.le)) hd.le
  · rw [div_le_iff₀ (by positivity),mul_right_comm ε,sq]
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact (lt_min_iff.mp hv).2.le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) (hx.trans hxy.le)
        hc.le (by positivity)) he.le)

assert_kernel_only same_log
assert_kernel_only flip_log
end TetraStereo.Engine.RingSaddle.Wiener.GridWeight
end
