module

public import TetraStereo.Engine.RingRotorSplitPoissonMeshBound
public import TetraStereo.Engine.RingRotorSplitExtremaLast

@[expose] public section

/-!
# Error controlled by mesh size and number of switches

For each fixed path and tolerance, all sufficiently fine partitions satisfy
a bound on the log likelihood with no factor depending on partition size.
A switch exactly at a partition point is attached to the following cell.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener.GridWeight
open Extrema

def turnSum (k : ℝ) (f : ℝ → ℝ) (x y : ℝ) :=
  ∑ᶠ t ∈ turns f x y, log (factor k t)

def signs (f : ℝ → ℝ) (r : ℕ → ℝ) (i : ℕ) := 2 * mark f (r i) - 1

variable {f : ℝ → ℝ} {k a b c d ε : ℝ}

theorem turnSum_add (h : Extrema.Path f) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (k : ℝ) :
    turnSum k f a c = turnSum k f a b + turnSum k f b c := by
  unfold turnSum
  rw [← turns_union f hab hbc]
  exact finsum_mem_union (turns_disjoint f a b c)
    (h.turns_finite ha hab) (h.turns_finite (ha.trans_le hab) hbc)

private theorem isolate (h : Extrema.Path f) (hk : 0 < k) (hc : 0 < c)
    (hcd : c ≤ d) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ turns f c d,
      ∀ x y : ℝ, c ≤ x → y ≤ d → t ∈ Ico x y → y-x < δ →
        turns f x y = {t} ∧
        |log (flip k x y * factor k x / factor k y) - log (factor k t)| ≤ ε := by
  have hf := h.turns_finite hc hcd
  rw [hf.eventually_all]
  intro t ht
  have hu : (turns f c d \ {t})ᶜ ∈ 𝓝 t :=
    (show (turns f c d \ {t}).Finite from hf.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ₁,h₁,ha⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨δ₂,h₂,hb⟩ := flip_log hk ht.2.1 he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₁),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₂)] with δ hd₁ hd₂
  intro x y hx hy hxy hd
  refine ⟨?_,hb x y (hc.trans_le hx) hxy (hd.trans hd₂)⟩
  refine Set.Subset.antisymm ?_ ?_
  swap
  · exact singleton_subset_iff.mpr ⟨hxy,ht.2⟩
  intro u hu
  have hm : u ∈ turns f c d := ⟨⟨hx.trans hu.1.1, hu.1.2.trans_le hy⟩, hu.2⟩
  have hb' : u ∈ Metric.ball t δ₁ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have hh := hd.trans (show δ < δ₁ from hd₁)
    constructor <;> linarith [hu.1.1,hu.1.2,hxy.1,hxy.2]
  exact by_contra fun hu' => ha hb' ⟨hm,hu'⟩

theorem cell_error (h : Extrema.Path f) (hk : 0 < k) (hc : 0 < c)
    (hcd : c ≤ d) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, c ≤ x → y ≤ d → x < y → y-x < δ →
      |log (cell k x y (2*mark f x-1) (2*mark f y-1)) + log (factor k x) -
        log (factor k y) - turnSum k f x y| ≤
        ε * (y-x + (turns f x y).ncard) := by
  obtain ⟨η,hη,hs⟩ := same_log hk hc he
  obtain ⟨δ,hδ,hf⟩ := (eventually_mem_nhdsWithin.and (isolate h hk hc hcd he)).exists
  refine ⟨min δ η, lt_min hδ hη,?_⟩
  intro x y hx hy hxy hd
  have hp := hc.trans_le hx
  have hq := hp.trans hxy
  have h₁ := factor_pos hk hp
  have h₂ := factor_pos hk hq
  have h₃ := cell_pos hk hp hxy (2*mark f x-1) (2*mark f y-1)
  rw [← log_mul h₃.ne' h₁.ne', ← log_div (mul_pos h₃ h₁).ne' h₂.ne']
  rcases (turns f x y).eq_empty_or_nonempty with ht | ⟨t,ht⟩
  · have hm := h.unchanged hp hxy.le ht
    simpa [turnSum,ht,cell,hm] using hs x y hx hxy (lt_min_iff.mp hd).2
  have hm : t ∈ turns f c d := ⟨⟨hx.trans ht.1.1,ht.1.2.trans_le hy⟩,ht.2⟩
  obtain ⟨ha,hb⟩ := hf t hm x y hx hy ht.1 (lt_min_iff.mp hd).1
  have hne : 2*mark f x-1 ≠ 2*mark f y-1 := by
    have hm' := h.parity hp hxy.le
    rw [ha,ncard_singleton,pow_one] at hm'
    rcases mark_cases f x with hh|hh <;> linarith
  simp only [turnSum,ha,ncard_singleton,Nat.cast_one,finsum_mem_singleton,cell,ite_eq_right hne]
  exact hb.trans (by linarith [mul_pos he (sub_pos.mpr hxy)])


theorem mesh_error (h : Extrema.Path f) (hk : 0 < k) (hc : 0 < c)
    (hcd : c ≤ d) (he : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (r : ℕ → ℝ), r 0 = c → r n = d →
      (∀ i < n, r i < r (i+1)) → (∀ i < n, r (i+1)-r i < δ) →
      |log (weight k r (signs f r) n) -
        (log (factor k d) - log (factor k c) + turnSum k f c d)| ≤
        ε * (d-c + (turns f c d).ncard) := by
  obtain ⟨δ,hδ,hs⟩ := cell_error h hk hc hcd he
  refine ⟨δ,hδ,?_⟩
  intro n r hr hn hlt hmesh
  have hmono : ∀ i j : ℕ, i ≤ j → j ≤ n → r i ≤ r j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj' ih => exact (ih (by omega)).trans (hlt j hj).le
  have hmem : ∀ i ≤ n, r i ∈ Icc c d := by
    intro i hi
    exact ⟨hr ▸ hmono 0 i (Nat.zero_le _) hi, (hmono i n hi le_rfl).trans_eq hn⟩
  have hsum : ∀ j ≤ n,
      |(∑ i ∈ Finset.range j, log (cell k (r i) (r (i+1)) (signs f r i) (signs f r (i+1)))) -
        (log (factor k (r j)) - log (factor k c) + turnSum k f c (r j))| ≤
        ε * (r j-c + (turns f c (r j)).ncard) := by
    intro j hj
    induction j with
    | zero => simp [hr,turnSum,turns]
    | succ j ih =>
      have hj' : j ≤ n := by omega
      have h₁ := abs_le.mp (ih hj')
      have h₂ := abs_le.mp (hs (r j) (r (j+1)) (hmem j hj').1 (hmem (j+1) hj).2
        (hlt j hj) (hmesh j hj))
      rw [Finset.sum_range_succ, turnSum_add h hc (hmem j hj').1 (hlt j hj).le,
        h.turns_count_add hc (hmem j hj').1 (hlt j hj).le, Nat.cast_add]
      unfold signs at h₁ ⊢
      exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1], by linarith only [h₁.2,h₂.2]⟩
  unfold weight
  rw [Real.log_prod]
  · simpa only [hn] using hsum n le_rfl
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (cell_pos hk (hc.trans_le (hmem i hi'.le).1) (hlt i hi') _ _).ne'

assert_kernel_only mesh_error

end TetraStereo.Engine.RingSaddle.Wiener.GridWeight
end
