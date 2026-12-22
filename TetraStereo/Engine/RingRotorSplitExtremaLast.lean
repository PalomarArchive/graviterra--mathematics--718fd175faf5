module

public import TetraStereo.Engine.RingRotorSplitExtremaMesh

@[expose] public section

/-!
# The last turn is the first attainment of the earlier final extreme
No uniqueness-of-extrema assumption is needed for this first-attainment identity.
The last **range** is selected from the whole turn set. Its physical first hitting
time need not be a stopping time, even though every deterministic range time is.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace TetraStereo.Engine.RingSaddle.Extrema

variable {f : ℝ → ℝ} {a b c d : ℝ}

/-- First time of attainment of a specified value (used only for attained values). -/
def firstTime (f : ℝ → ℝ) (v : ℝ) : ℝ := sInf {t | 0 ≤ t ∧ f t = v}

/-- The earlier of the two final record times. -/
def early (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  min (firstTime f (high f c)) (firstTime f (low f c))

namespace Path

private theorem parity_mesh (f : ℝ → ℝ) (n : ℕ) (r : ℕ → ℝ) :
    2 * mark f (r n) - 1 =
    (-1 : ℝ) ^ (∑ i ∈ Finset.range n,
      if mark f (r i) = mark f (r (i+1)) then (0 : ℕ) else 1) * (2 * mark f (r 0) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_add,mul_comm (_ ^ _),mul_assoc,← ih]
    split
    · rename_i he
      simp [he]
    · rename_i he
      rcases mark_cases f (r n) with h1|h1 <;> rcases mark_cases f (r (n+1)) with h2|h2 <;>
        simp [h1,h2] at he <;> norm_num [h1,h2]

theorem parity (h : Path f) (hc : 0 < c) (hcd : c ≤ d) :
    2 * mark f d - 1 = (-1 : ℝ) ^ (turns f c d).ncard * (2 * mark f c - 1) := by
  rcases hcd.eq_or_lt with rfl|hcd
  · simp [turns]
  obtain ⟨ε,hε,hm⟩ := h.mesh_count hc hcd.le
  obtain ⟨n,hn⟩ := exists_nat_gt ((d-c)/ε)
  have hn' : 0 < (n : ℝ) := lt_trans (div_pos (sub_pos.mpr hcd) hε) hn
  let s := (d-c)/n
  have hs : 0 < s := div_pos (sub_pos.mpr hcd) hn'
  have hs' : s < ε := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hε).mp hn)
  let r := fun i : ℕ => c + (i : ℝ) * s
  have hr : r 0 = c := by simp [r]
  have hnr : r n = d := by
    dsimp [r,s]
    rw [mul_div_cancel₀ _ hn'.ne']
    ring
  have he : ∀ i : ℕ, r (i+1) - r i = s := by
    intro i
    simp [r]
    ring
  have hcnt := hm n r hr hnr (fun i _ => sub_pos.mp ((he i).symm ▸ hs))
    (fun i _ => (he i).trans_lt hs')
  have hp := parity_mesh f n r
  rwa [hr, hnr, hcnt] at hp

theorem unchanged (h : Path f) (hc : 0 < c) (hcd : c ≤ d) (ht : turns f c d = ∅) :
    mark f d = mark f c := by
  have he := h.parity hc hcd
  rw [ht,ncard_empty,pow_zero] at he
  linarith

theorem opposite (h : Path f) (hc : 0 < c) (hcd : c ≤ d) (ht : turns f c d = {c}) :
    mark f d = 1 - mark f c := by
  have he := h.parity hc hcd
  rw [ht,ncard_singleton,pow_one] at he
  linarith

theorem endpoint_first (h : Path f) (hc : 0 < c) :
    IsLeast {t | 0 ≤ t ∧ f t = f (hit f c)} (hit f c) := by
  refine ⟨⟨h.hit_nonneg c,rfl⟩,?_⟩
  rintro u ⟨hu,he⟩
  by_contra! hut
  obtain ⟨s,hs,hs'⟩ := (h.first c).1.2
  have hst : s < hit f c := by
    refine lt_of_le_of_ne hs.2 fun he' => ?_
    rw [he',sub_self,abs_zero] at hs'
    exact hc.not_ge hs'
  rw [← he] at hs'
  rcases le_total u s with hus|hsu
  · rw [abs_sub_comm] at hs'
    exact (h.strict_before hst ⟨hu,hus⟩).not_ge hs'
  · exact (h.strict_before hut ⟨hs.1,hsu⟩).not_ge hs'

theorem time_endpoint (h : Path f) (hc : 0 < c) :
    firstTime f (f (hit f c)) = hit f c := (h.endpoint_first hc).csInf_eq

/-- A sole switch at the left endpoint forces the entire final leg. -/
theorem final_leg (h : Path f) (hc : 0 < c) (hcd : c < d)
    (ht : turns f c d = {c}) :
    mark f d = 1 - mark f c ∧ high f d - high f c = (d-c) * mark f d := by
  refine ⟨h.opposite hc hcd.le ht,?_⟩
  have he : ∀ x ∈ Ioc c d, mark f x = mark f d := by
    intro x hx
    refine (h.unchanged (hc.trans hx.1) hx.2 ?_).symm
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨hz,hs⟩
    have hm : z ∈ turns f c d := ⟨⟨hx.1.le.trans hz.1,hz.2⟩,hs⟩
    rw [ht,mem_singleton_iff] at hm
    exact (hx.1.trans_le hz.1).ne hm.symm
  have hi : (∫ x in c..d, mark f x) = ∫ _ in c..d, mark f d :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx =>
      he x (by simpa [uIoc_of_le hcd.le] using hx))
  rw [h.integral hc hcd.le,intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi

/-- The parity is fixed at the *incoming* end of the plateau, even on paths that
visit the same extreme again before the final range. -/
theorem record_pair (h : Path f) (hc : 0 < c) (hcd : c < d)
    (ht : turns f c d = {c}) :
    (mark f d = 1 ∧ f (hit f d) = high f d ∧ f (hit f c) = low f d) ∨
    (mark f d = 0 ∧ f (hit f d) = low f d ∧ f (hit f c) = high f d) := by
  obtain ⟨hp,hh⟩ := h.final_leg hc hcd ht
  have hd := hc.trans hcd
  have he := h.endpoint hd
  have he' := h.endpoint hc
  have hr := h.range_eq hd.le
  rcases mark_cases f d with hm|hm
  · right
    rw [hm] at hp hh he
    rw [show mark f c = 1 by linarith] at he'
    exact ⟨hm,by linarith,by linarith⟩
  · left
    rw [hm] at hp hh he
    rw [show mark f c = 0 by linarith] at he'
    exact ⟨hm,by linarith,by linarith⟩

theorem last_turn (h : Path f) (ht : IsGreatest (turns f 0 d) c) :
    early f d = hit f c ∧
    max (firstTime f (high f d)) (firstTime f (low f d)) = hit f d := by
  have hc := ht.1.2.1
  have hcd := ht.1.1.2
  have hs : turns f c d = {c} := by
    ext z
    constructor
    · rintro ⟨hz,hz'⟩
      exact le_antisymm (ht.2 ⟨⟨hz'.1.le,hz.2⟩,hz'⟩) hz.1
    · rintro rfl
      exact ⟨⟨le_rfl,hcd⟩,ht.1.2⟩
  have hlt := (h.hit_strict hc.le hcd).le
  have ht₁ := h.time_endpoint hc
  have ht₂ := h.time_endpoint (hc.trans hcd)
  unfold early
  rcases h.record_pair hc hcd hs with ⟨_,hx,hy⟩|⟨_,hx,hy⟩
  · rw [hx] at ht₂
    rw [hy] at ht₁
    rw [ht₁,ht₂,min_eq_right hlt,max_eq_left hlt]
    exact ⟨rfl,rfl⟩
  · rw [hx] at ht₂
    rw [hy] at ht₁
    rw [ht₁,ht₂,min_eq_left hlt,max_eq_right hlt]
    exact ⟨rfl,rfl⟩

assert_kernel_only parity
assert_kernel_only last_turn

theorem last_of_nonempty (h : Path f) (hne : (turns f 0 d).Nonempty) :
    ∃ c, IsGreatest (turns f 0 d) c := by
  obtain ⟨a,ha⟩ := hne
  have hfin := h.turns_finite ha.2.1 ha.1.2.le
  obtain ⟨c,hc⟩ := hfin.isCompact.exists_isGreatest ⟨a,⟨le_rfl,ha.1.2⟩,ha.2⟩
  refine ⟨c,⟨⟨hc.1.2.1.le,hc.1.1.2⟩,hc.1.2⟩,?_⟩
  intro b hb
  rcases le_total b a with hba|hab
  · exact hba.trans hc.1.1.1
  · exact hc.2 ⟨⟨hab,hb.1.2⟩,hb.2⟩

/-- Visiting both sides of the start suffices for a last turn to exist.
No assumption of infinitely many switches at small scales is needed. -/
theorem last_of_two_sides (h : Path f) (hd : 0 < d)
    (hl : low f d < f 0) (hu : f 0 < high f d) :
    ∃ c, IsGreatest (turns f 0 d) c := by
  apply h.last_of_nonempty
  by_contra hempty
  have hr := h.range_eq hd.le
  obtain ⟨c,hc,hb⟩ := exists_between
    (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  have hcd : c ≤ d := by linarith
  have he : ∀ x ∈ Ioc c d, mark f x = mark f d := by
    intro x hx
    refine (h.unchanged (hc.trans hx.1) hx.2 ?_).symm
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨hz,hs⟩
    exact hempty ⟨z,⟨hs.1.le,hz.2⟩,hs⟩
  have hi : (∫ x in c..d, mark f x) = ∫ _ in c..d, mark f d :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx =>
      he x (by simpa [uIoc_of_le hcd] using hx))
  rw [h.integral hc hcd,intervalIntegral.integral_const,smul_eq_mul] at hi
  have ht : (0 : ℝ) ∈ Icc 0 (hit f c) := ⟨le_rfl,h.hit_nonneg c⟩
  rcases mark_cases f d with hm|hm
  · rw [hm] at hi
    linarith [h.range_eq hc.le,h.low_le ht]
  · rw [hm] at hi
    linarith [h.range_eq hc.le,h.le_high ht]

theorem last_iff_two_sides (h : Path f) (hd : 0 < d) :
    (∃ c, IsGreatest (turns f 0 d) c) ↔ low f d < f 0 ∧ f 0 < high f d := by
  refine ⟨?_,fun hh => h.last_of_two_sides hd hh.1 hh.2⟩
  rintro ⟨c,hc⟩
  have ht : 0 < early f d := by
    rw [(h.last_turn hc).1]
    exact (h.hit_nonneg 0).trans_lt (h.hit_strict le_rfl hc.1.2.1)
  have h0 : (0 : ℝ) ∈ Icc 0 (hit f d) := ⟨le_rfl,h.hit_nonneg d⟩
  have he : firstTime f (f 0) ≤ 0 :=
    csInf_le ⟨0,fun _ hs => hs.1⟩ ⟨le_rfl,rfl⟩
  constructor
  · refine lt_of_le_of_ne (h.low_le h0) fun e => ?_
    rw [early,e] at ht
    exact ht.not_ge ((min_le_right _ _).trans he)
  · refine lt_of_le_of_ne (h.le_high h0) fun e => ?_
    rw [early,← e] at ht
    exact ht.not_ge ((min_le_left _ _).trans he)

assert_kernel_only last_iff_two_sides

end Path
end TetraStereo.Engine.RingSaddle.Extrema
end
