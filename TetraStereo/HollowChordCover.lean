module

public import TetraStereo.HollowChordRadius

@[expose] public section

/-!
# The covering step for a projection along a chord

The transfer of covering multiplicity works for any available chord, including
ones shorter than the rational diameter. The estimate for the infimum is a
consequence of this transfer and does not assume attainment.
-/

open Set
open scoped Pointwise

namespace Hollow.Chord

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {Λ : Set E} {K : Set (E × ℝ)} {x : E} {L r : ℝ} {ι : Type*}

/-- Every translate contains distinct grid points indexed by ι. -/
def multiple (Λ S : Set E) (ι : Type*) (r : ℝ) : Prop :=
  ∀ z : E, ∃ f : ι → E, Function.Injective f ∧
    ∀ i, f i ∈ Λ ∩ (z +ᵥ (r • S))

private theorem interior_sum (hK : Convex ℝ K) {p q : E × ℝ}
    (hp : p ∈ interior K) (hq : q ∈ K) (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    r • p + s • q ∈ (r+s) • interior K := by
  have hpos := add_pos_of_pos_of_nonneg hr hs
  have hm := hK.combo_interior_self_mem_interior hp hq (div_pos hr hpos)
    (div_nonneg hs hpos.le) (by rw [← add_div,div_self hpos.ne'])
  exact ⟨_,hm,by dsimp only; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
    mul_div_cancel₀ _ hpos.ne']⟩

/-- Multiplicity transfer, in the interior and with the full additive cost. -/
theorem multiple_lift (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hL : x ∈ level K L) (hl : 0 < L) (hr : 0 < r)
    (h : multiple Λ (interior (Prod.fst '' K)) ι r) (m : ℕ) :
    multiple (grid Λ) (interior K) (ι × Fin m) (r + m/L) := by
  intro z
  let s : ℝ := m/L
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hl.le
  have hsL : s*L = m := div_mul_cancel₀ _ hl.ne'
  obtain ⟨f,hf,hf'⟩ := h (z.1 + s • x)
  let C := z +ᵥ ((r+s) • interior K)
  have hc : Convex ℝ C := (hK.interior.smul _).vadd _
  have lifts : ∀ i, f i ∈ Λ ∩ level C (m:ℝ) := by
    intro i
    obtain ⟨hlat,_,⟨y,hy,rfl⟩,he⟩ := hf' i
    have hy' : y ∈ level (interior K) 0 := by
      rw [← level_interior hK hi hL le_rfl hl, level_zero]
      exact hy
    obtain ⟨w,hw,_⟩ := hy'
    obtain ⟨a,ha,haL⟩ := hL
    have hh : z.1 + (r • y + s • x) = f i := by
      change z.1 + s • x + r • y = f i at he
      rwa [add_comm (r • y), ← add_assoc]
    refine ⟨hlat, z.2 + (r*w + s*a), ?_, ?_⟩
    · exact ⟨_,interior_sum hK hw ha hr hs,Prod.ext hh rfl⟩
    · refine ⟨_,interior_sum hK hw haL hr hs,Prod.ext hh ?_⟩
      change z.2 + (r*w + s*(a+L)) = z.2 + (r*w + s*a) + m
      rw [mul_add,hsL,add_assoc,add_assoc]
  obtain ⟨g,hg,hg'⟩ := blocks hc hf lifts
  exact ⟨g,hg,fun p => (hg' p).1⟩

/-- Covering radii of successive projections. -/
theorem radius_step (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hL : x ∈ level K L) (hl : 0 < L) (hp : Periodic Λ) :
    radius (grid Λ) K ≤ radius Λ (Prod.fst '' K) + 1/L := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_sub_iff_add_lt.mpr h)
  have hi' : (interior (Prod.fst '' K)).Nonempty :=
    (hi.image Prod.fst).mono (isOpenMap_fst.image_interior_subset K)
  have hc : Convex ℝ (Prod.fst '' K) := by rw [← level_zero]; exact level_convex hK
  have hcov := interior_cover hp hi' hc hr
  have hm : multiple Λ (interior (Prod.fst '' K)) Unit r := by
    intro z
    obtain ⟨y,hy,hz⟩ := hcov.2 z
    exact ⟨fun _ => z+r • y, fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨hz,_,⟨y,hy,rfl⟩,rfl⟩⟩
  have hbig := multiple_lift hK hi hL hl hcov.1 hm 1
  rw [Nat.cast_one] at hbig
  apply (lt_sub_iff_add_lt.mp hr').not_ge
  apply radius_le
  refine ⟨add_pos hcov.1 (div_pos zero_lt_one hl),fun z => ?_⟩
  obtain ⟨_,_,hen⟩ := hbig z
  obtain ⟨hgrid,_,⟨y,hy,rfl⟩,he⟩ := hen ((),0)
  exact ⟨y,interior_subset hy,by rw [← he] at hgrid; exact hgrid⟩

/-- First projection from a hollow body. -/
theorem hollow_step (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hL : x ∈ level K L) (hl : 0 < L) (hp : Periodic Λ)
    (hh : Disjoint (grid Λ) (interior K)) :
    1 - 1/L ≤ radius Λ (Prod.fst '' K) :=
  sub_le_iff_le_add.mpr ((hollow_radius (periodic_grid hp) hi hK hh).trans
    (radius_step hK hi hL hl hp))

theorem integer_periodic : Periodic {x : ℝ | ∃ k : ℤ, x = k} := by
  refine ⟨⟨0,by simp⟩,Icc (0:ℝ) 1,isCompact_Icc,fun z =>
    ⟨z-⌊z⌋,⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one z]⟩,?_⟩⟩
  rintro p ⟨k,rfl⟩
  exact ⟨⌊z⌋+k, by rw [sub_sub_cancel,Int.cast_add]⟩

end Hollow.Chord
assert_kernel_only Hollow.Chord.multiple_lift
#print axioms Hollow.Chord.multiple_lift
assert_kernel_only Hollow.Chord.radius_step
#print axioms Hollow.Chord.radius_step
assert_kernel_only Hollow.Chord.hollow_step
#print axioms Hollow.Chord.hollow_step
assert_kernel_only Hollow.Chord.integer_periodic
#print axioms Hollow.Chord.integer_periodic
