module

public import TetraStereo.HollowChordLift

@[expose] public section

/-!
# Covering radii and hollow translates

All arguments use the infimum over positive scales at which every translate
meets the grid. Compact representatives suffice. A tube argument produces a
hollow translate even at the critical scale.
-/

open Set Filter Topology
open scoped Pointwise

namespace Hollow.Chord

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {Λ S : Set E} {r : ℝ}

/-- Compact representatives for the shifts, with the origin on the grid. -/
def Periodic (Λ : Set E) : Prop :=
  (0:E) ∈ Λ ∧ ∃ D : Set E, IsCompact D ∧ ∀ z : E, ∃ d ∈ D, ∀ p ∈ Λ, z - d + p ∈ Λ

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Module ℝ E] in
theorem periodic_grid (hp : Periodic Λ) : Periodic (grid Λ) := by
  obtain ⟨hzero,D,hD,hd⟩ := hp
  refine ⟨⟨hzero,0,by simp⟩,D ×ˢ Icc (0:ℝ) 1,hD.prod isCompact_Icc,?_⟩
  rintro ⟨z,a⟩
  obtain ⟨d,hd',he⟩ := hd z
  refine ⟨(d,a-⌊a⌋),⟨hd',sub_nonneg.mpr (Int.floor_le _),?_⟩,?_⟩
  · change a - ⌊a⌋ ≤ 1
    linarith [Int.lt_floor_add_one a]
  · rintro ⟨p,b⟩ ⟨hp,k,hk⟩
    refine ⟨he p hp,⌊a⌋+k,?_⟩
    change b = k at hk
    change a-(a-⌊a⌋)+b = _
    rw [hk, Int.cast_add, sub_sub_cancel]

/-- Positive scales for which every translate hits the grid. -/
def scales (Λ S : Set E) : Set ℝ :=
  {t | 0 < t ∧ ∀ z : E, ∃ x ∈ S, z + t • x ∈ Λ}

noncomputable def radius (Λ S : Set E) := sInf (scales Λ S)

/-- This only needs one interior point. No boundedness assumption on S. -/
theorem scales_nonempty (hp : Periodic Λ) (hi : (interior S).Nonempty) :
    (scales Λ S).Nonempty := by
  obtain ⟨hzero,D,hD,hd⟩ := hp
  obtain ⟨x,hx⟩ := hi
  have hc : Continuous (fun p : ℝ × E => x - p.1 • p.2) :=
    continuous_const.sub (continuous_fst.smul continuous_snd)
  have hu := (show IsOpen (interior S) from isOpen_interior).preimage hc
  have ht : ({(0:ℝ)} ×ˢ D) ⊆ (fun p : ℝ × E => x - p.1 • p.2) ⁻¹' interior S := by
    rintro ⟨t,d⟩ ⟨h,_⟩
    change t = 0 at h
    change x - t • d ∈ interior S
    simpa [h] using hx
  obtain ⟨U,V,hU,_,h0,hV,he⟩ := generalized_tube_lemma isCompact_singleton hD hu ht
  obtain ⟨t,ht,htU⟩ := (eventually_mem_set.mpr (hU.mem_nhds (h0 rfl))).exists_gt
  refine ⟨t⁻¹,inv_pos.mpr ht,fun z => ?_⟩
  obtain ⟨d,hd',hadd⟩ := hd (z + t⁻¹ • x)
  have hx' : x - t • d ∈ interior S := he (a := (t,d)) ⟨htU,hV hd'⟩
  refine ⟨_,interior_subset hx',?_⟩
  rw [smul_sub, inv_smul_smul₀ ht.ne', ← add_sub_assoc]
  simpa using hadd 0 hzero

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace E] in
theorem radius_le (hr : r ∈ scales Λ S) : radius Λ S ≤ r :=
  csInf_le ⟨0,fun _ h => h.1.le⟩ hr

/-- For a positive scale at or below the infimum there is a translate whose
interior misses the grid. Compact representatives handle the endpoint. -/
theorem hollow_translate (hp : Periodic Λ) (hr : 0 < r) (h : r ≤ radius Λ S) :
    ∃ z : E, ∀ x ∈ interior S, z + r • x ∉ Λ := by
  by_contra! hn
  obtain ⟨_,D,hD,hd⟩ := hp
  let A := {p : ℝ × E | 0 < p.1 ∧ ∃ w ∈ Λ, p.1⁻¹ • (w - p.2) ∈ interior S}
  have ho : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hp,w,hw,hx⟩
    have hc : ContinuousAt (fun q : ℝ × E => q.1⁻¹ • (w-q.2)) p :=
      (continuous_fst.continuousAt.inv₀ hp.ne').smul
        (continuous_const.sub continuous_snd).continuousAt
    have ht := hc (isOpen_interior.mem_nhds hx)
    exact Filter.mem_of_superset (Filter.inter_mem
      (continuous_fst.continuousAt (Ioi_mem_nhds hp)) ht) fun _ hy =>
        ⟨hy.1,w,hw,hy.2⟩
  have ht : {r} ×ˢ D ⊆ A := by
    rintro ⟨t,d⟩ ⟨he,_⟩
    change t = r at he
    subst t
    obtain ⟨x,hx,hg⟩ := hn d
    refine ⟨hr,_,hg,?_⟩
    change r⁻¹ • (d+r • x-d) ∈ interior S
    rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  obtain ⟨U,V,hU,_,h0,hV,he⟩ := generalized_tube_lemma isCompact_singleton hD ho ht
  obtain ⟨t,ht,htU⟩ := (eventually_mem_set.mpr
    (Filter.inter_mem (Ioi_mem_nhds hr) (hU.mem_nhds (h0 rfl)))).exists_lt
  apply ht.not_ge
  apply h.trans
  apply radius_le
  refine ⟨htU.1,fun z => ?_⟩
  obtain ⟨d,hd',hadd⟩ := hd z
  obtain ⟨_,w,hw,hx⟩ := he (a := (t,d)) ⟨htU.2,hV hd'⟩
  change t⁻¹ • (w-d) ∈ interior S at hx
  refine ⟨_,interior_subset hx,?_⟩
  rw [smul_inv_smul₀ (show 0 < t from htU.1).ne', ← add_sub_assoc, add_sub_right_comm]
  exact hadd _ hw

/-- Covering at any larger scale can use interior points only. -/
theorem interior_cover (hp : Periodic Λ) (hi : (interior S).Nonempty)
    (hc : Convex ℝ S) (hr : radius Λ S < r) : r ∈ scales Λ (interior S) := by
  obtain ⟨s,⟨hs,hcov⟩,hsr⟩ := exists_lt_of_csInf_lt (scales_nonempty hp hi) hr
  obtain ⟨x,hx⟩ := hi
  have hpos := hs.trans hsr
  refine ⟨hpos,fun z => ?_⟩
  obtain ⟨y,hy,hy'⟩ := hcov (z+(r-s) • x)
  have hm := hc.combo_interior_self_mem_interior hx hy (div_pos (sub_pos.mpr hsr) hpos)
    (div_nonneg hs.le hpos.le) (by rw [← add_div,sub_add_cancel,div_self hpos.ne'])
  refine ⟨_,hm,?_⟩
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
    mul_div_cancel₀ _ hpos.ne', ← add_assoc]

theorem hollow_radius (hp : Periodic Λ) (hi : (interior S).Nonempty)
    (hc : Convex ℝ S) (hh : Disjoint Λ (interior S)) : 1 ≤ radius Λ S := by
  by_contra! h
  obtain ⟨x,hx,hg⟩ := (interior_cover hp hi hc h).2 0
  rw [one_smul,zero_add] at hg
  exact Set.disjoint_left.mp hh hg hx

end Hollow.Chord
assert_kernel_only Hollow.Chord.periodic_grid
#print axioms Hollow.Chord.periodic_grid
assert_kernel_only Hollow.Chord.scales_nonempty
#print axioms Hollow.Chord.scales_nonempty
assert_kernel_only Hollow.Chord.radius_le
#print axioms Hollow.Chord.radius_le
assert_kernel_only Hollow.Chord.hollow_translate
#print axioms Hollow.Chord.hollow_translate
assert_kernel_only Hollow.Chord.interior_cover
#print axioms Hollow.Chord.interior_cover
assert_kernel_only Hollow.Chord.hollow_radius
#print axioms Hollow.Chord.hollow_radius
