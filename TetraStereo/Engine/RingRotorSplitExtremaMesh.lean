module

public import TetraStereo.Engine.RingRotorSplitExtremaSlope
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

/-!
# Exact switch counts from arbitrary fine meshes
A mark at first attainment remembers the incoming side, so the counting intervals
are left-closed and right-open. Uniform recovery on compact positive range intervals
uses only a pathwise mesh threshold. The partitions need not be nested.
-/

noncomputable section
open Set Filter Topology

namespace TetraStereo.Engine.RingSaddle.Extrema

/-- A switch changes the mark immediately to the right of a positive range. -/
def Switch (f : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < x ∧ ∀ᶠ z in 𝓝[>] x, mark f z ≠ mark f x

def turns (f : ℝ → ℝ) (c d : ℝ) := {x | x ∈ Ico c d ∧ Switch f x}

variable {f : ℝ → ℝ} {a b c d x : ℝ}

theorem turns_union (f : ℝ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    turns f a b ∪ turns f b c = turns f a c := by
  change Ico a b ∩ {x | Switch f x} ∪ Ico b c ∩ {x | Switch f x} =
    Ico a c ∩ {x | Switch f x}
  rw [← union_inter_distrib_right, Ico_union_Ico_eq_Ico hab hbc]

theorem turns_disjoint (f : ℝ → ℝ) (a b c : ℝ) :
    Disjoint (turns f a b) (turns f b c) :=
  disjoint_left.mpr fun _ ha hb => ha.1.2.not_ge hb.1.1

namespace Path

private theorem mark_eventually {L : Filter ℝ} [L.NeBot] {y : ℝ}
    (hy : Tendsto (mark f) L (𝓝 y)) : ∀ᶠ z in L, mark f z = y := by
  have he : y ∈ ({0,1} : Set ℝ) :=
    (show ({0,1} : Set ℝ).Finite by simp).isClosed.mem_of_tendsto hy
      (Eventually.of_forall fun z => mark_cases f z)
  filter_upwards [hy.eventually (Metric.ball_mem_nhds y one_pos)] with z hz
  rw [Real.dist_eq] at hz
  change y = 0 ∨ y = 1 at he
  rcases he with rfl|rfl <;> rcases mark_cases f z with e|e <;> simp_all

theorem mark_left_interval (h : Path f) (hc : 0 < c) :
    ∃ l < c, ∀ z ∈ Ioc l c, mark f z = mark f c := by
  obtain ⟨l,hl,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (mark_eventually (h.mark_left hc))
  refine ⟨l,hl,fun z hz => ?_⟩
  rcases lt_or_eq_of_le hz.2 with hz'|rfl
  · exact he ⟨hz.1,hz'⟩
  · rfl

theorem mark_right_interval (h : Path f) (hc : 0 < c) :
    ∃ u > c, ∃ y : ℝ, ∀ z ∈ Ioo c u, mark f z = y := by
  obtain ⟨y,hy⟩ := h.mark_right hc
  obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mark_eventually hy)
  exact ⟨u,hu,y,fun _ hz => he hz⟩

private theorem no_turn_inside (he : ∀ z ∈ Ioo a b, mark f z = mark f x)
    (hx : x ∈ Ioo a b) : ¬Switch f x := by
  intro hsw
  obtain ⟨z,hz,hz'⟩ := (hsw.2.and (Ioo_mem_nhdsGT hx.2)).exists
  exact hz (he z ⟨hx.1.trans hz'.1,hz'.2⟩)

private theorem local_mesh (h : Path f) (hx : 0 < x) :
    ∃ U : Set ℝ, x ∈ U ∧ IsOpen U ∧ (∀ z ∈ U, Switch f z → z = x) ∧
    ∀ a ∈ U, ∀ b ∈ U, a ≤ b →
      (if mark f a = mark f b then (0 : ℕ) else 1) = (turns f a b).ncard := by
  obtain ⟨l,hl,hL⟩ := h.mark_left_interval hx
  obtain ⟨u,hu,y,hR⟩ := h.mark_right_interval hx
  have huniq : ∀ z ∈ Ioo l u, Switch f z → z = x := by
    intro z hz hs
    rcases lt_trichotomy z x with hzx|hzx|hxz
    · have he := hL z ⟨hz.1,hzx.le⟩
      exact (no_turn_inside (a := l) (b := x)
        (fun t ht => (hL t ⟨ht.1,ht.2.le⟩).trans he.symm) ⟨hz.1,hzx⟩ hs).elim
    · exact hzx
    · have he := hR z ⟨hxz,hz.2⟩
      exact (no_turn_inside (a := x) (b := u)
        (fun t ht => (hR t ht).trans he.symm) ⟨hxz,hz.2⟩ hs).elim
  refine ⟨Ioo l u,⟨hl,hu⟩,isOpen_Ioo,huniq,?_⟩
  intro a ha b hb hab
  have hone : ∀ z ∈ turns f a b, z = x := by
    rintro z ⟨hz,hs⟩
    exact huniq z ⟨ha.1.trans_le hz.1,hz.2.trans hb.2⟩ hs
  have hmem : x ∈ turns f a b ↔ mark f a ≠ mark f b := by
    constructor
    · rintro ⟨⟨hax,hxb⟩,hs⟩ he
      obtain ⟨z,hz,hz'⟩ := (hs.2.and (Ioo_mem_nhdsGT hu)).exists
      exact hz ((hR z hz').trans (((hR b ⟨hxb,hb.2⟩).symm.trans he.symm).trans
        (hL a ⟨ha.1,hax⟩)))
    · intro he
      have hax : a ≤ x := by
        by_contra! hxa
        exact he ((hR a ⟨hxa,ha.2⟩).trans (hR b ⟨hxa.trans_le hab,hb.2⟩).symm)
      have hxb : x < b := by
        by_contra! hbx
        exact he ((hL a ⟨ha.1,hab.trans hbx⟩).trans (hL b ⟨hb.1,hbx⟩).symm)
      refine ⟨⟨hax,hxb⟩,hx,?_⟩
      filter_upwards [Ioo_mem_nhdsGT hu] with z hz
      intro e
      exact he ((hL a ⟨ha.1,hax⟩).trans (e.symm.trans
        ((hR z hz).trans (hR b ⟨hxb,hb.2⟩).symm)))
  split
  · rename_i he
    have ht : turns f a b = ∅ := eq_empty_of_forall_notMem fun z hz =>
      hmem.mp ((hone z hz) ▸ hz) he
    simp [ht]
  · rename_i he
    have ht : turns f a b = {x} := by
      ext z
      exact ⟨fun hz => hone z hz, fun hz => (show z = x from hz).symm ▸ hmem.mpr he⟩
    simp [ht]

private theorem chart_cover (h : Path f) (hc : 0 < c) (d : ℝ) :
    ∃ U : Icc c d → Set ℝ, (∀ i, IsOpen (U i)) ∧ Icc c d ⊆ ⋃ i, U i ∧
      (∀ i z, z ∈ U i → Switch f z → z = i.val) ∧
      ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, a ≤ b →
        (if mark f a = mark f b then (0 : ℕ) else 1) = (turns f a b).ncard := by
  choose U hU ho hu hs using fun i : Icc c d => h.local_mesh (hc.trans_le i.property.1)
  exact ⟨U,ho,fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hU _⟩,hu,hs⟩

theorem turns_finite (h : Path f) (hc : 0 < c) (_hcd : c ≤ d) :
    (turns f c d).Finite := by
  obtain ⟨U,ho,hcov,hu,_⟩ := h.chart_cover hc d
  obtain ⟨t,ht⟩ := isCompact_Icc.elim_finite_subcover U ho hcov
  refine (t.finite_toSet.image Subtype.val).subset ?_
  rintro z ⟨hz,hs⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht ⟨hz.1,hz.2.le⟩)
  obtain ⟨hit,hzi⟩ := mem_iUnion.mp hi
  exact ⟨i,hit,(hu i z hzi hs).symm⟩

theorem turns_count_add (h : Path f) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (turns f a c).ncard = (turns f a b).ncard + (turns f b c).ncard := by
  rw [← turns_union f hab hbc]
  exact ncard_union_eq (turns_disjoint f a b c)
    (h.turns_finite ha hab) (h.turns_finite (ha.trans_le hab) hbc)

private theorem mesh_interval (h : Path f) (hc : 0 < c) (d : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Icc c d, ∀ b, a ≤ b → b - a < ε →
      (if mark f a = mark f b then (0 : ℕ) else 1) = (turns f a b).ncard := by
  obtain ⟨U,ho,hcov,_,hs⟩ := h.chart_cover hc d
  obtain ⟨ε,hε,hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc ho hcov
  refine ⟨ε,hε,?_⟩
  intro a ha b hab hba
  obtain ⟨i,hi⟩ := hball a ha
  refine hs i a (hi (Metric.mem_ball_self hε)) b (hi ?_) hab
  simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)] using hba

/-- Exact even if a partition node coincides with a switch. The incoming mark at
such a node counts its switch on the following interval. -/
theorem mesh_count (h : Path f) (hc : 0 < c) (_hcd : c ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (r : ℕ → ℝ), r 0 = c → r n = d →
      (∀ i < n, r i < r (i+1)) → (∀ i < n, r (i+1) - r i < ε) →
      (∑ i ∈ Finset.range n, if mark f (r i) = mark f (r (i+1)) then (0 : ℕ) else 1) =
        (turns f c d).ncard := by
  obtain ⟨ε,hε,he⟩ := h.mesh_interval hc d
  refine ⟨ε,hε,?_⟩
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
      (∑ i ∈ Finset.range j, if mark f (r i) = mark f (r (i+1)) then (0 : ℕ) else 1) =
        (turns f c (r j)).ncard := by
    intro j hj
    induction j with
    | zero => simp [hr,turns]
    | succ j ih =>
      have hj' : j ≤ n := by omega
      rw [Finset.sum_range_succ, ih hj', he _ (hmem j hj') _ (hlt j hj).le (hmesh j hj),
        h.turns_count_add hc (hmem j hj').1 (hlt j hj).le]
  simpa only [hn] using hsum n le_rfl

assert_kernel_only turns_finite
assert_kernel_only mesh_count

end Path
end TetraStereo.Engine.RingSaddle.Extrema
end
