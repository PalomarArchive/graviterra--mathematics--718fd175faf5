module

public import TetraStereo.HollowChord

@[expose] public section

/-!
# Interior lifting, point multiplicity and covering

The vertical lattice is ℤ. The horizontal tests can be any subset Λ of the
base. Once the body has interior, each interior point of a chord level below
the maximum has a whole closed chord in the interior. Rounding its lower
endpoint gives an explicit lift without a strict-length perturbation.
-/

open Set
open scoped Pointwise

namespace Hollow.Chord

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set (E × ℝ)} {x y : E} {L a b t : ℝ}

section Topology

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

private theorem mixed (hK : Convex ℝ K) (hx : x ∈ level (interior K) a)
    (hy : y ∈ level K b) {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hs : r + q = 1) :
    r • x + q • y ∈ level (interior K) (r*a + q*b) := by
  obtain ⟨u,hu,hua⟩ := hx
  obtain ⟨w,hw,hwb⟩ := hy
  refine ⟨r*u + q*w, hK.combo_interior_self_mem_interior hu hw hr hq hs, ?_⟩
  rw [show r*u + q*w + (r*a + q*b) = r*(u+a) + q*(w+b) by ring]
  exact hK.combo_interior_self_mem_interior hua hwb hr hq hs

/-- Strictness at the maximum is essential for this identity. -/
theorem level_interior (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hL : x ∈ level K L) (ht : 0 ≤ t) (htL : t < L) :
    interior (level K t) = level (interior K) t := by
  obtain ⟨⟨z,w⟩,hw⟩ := hi
  have hl := ht.trans_lt htL
  have hy : ((1-t/L) • z + (t/L) • x) ∈ level (interior K) t := by
    have hz : z ∈ level (interior K) 0 := ⟨w,hw,by rwa [add_zero]⟩
    simpa only [mul_zero, zero_add, div_mul_cancel₀ _ hl.ne'] using
      mixed hK hz hL (sub_pos.mpr ((div_lt_one hl).mpr htL)) (div_nonneg ht hl.le)
        (sub_add_cancel _ _)
  apply Subset.antisymm
  · intro y h
    let p := (1-t/L) • z + (t/L) • x
    have he := AffineMap.lineMap_apply_one (k := ℝ) p y
    obtain ⟨s,hs,hmem⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
      (mem_interior_iff_mem_nhds.mp h) |>.exists_gt
    have ho : y ∈ openSegment ℝ p (AffineMap.lineMap p y s) := by
      nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) p y, ← image_openSegment]
      exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, hs⟩, he⟩
    obtain ⟨r,q,hr,hq,hsum,heq⟩ := ho
    have hc := mixed hK hy hmem hr hq.le hsum
    change r • p + q • AffineMap.lineMap p y s ∈ level (interior K) (r*t+q*t) at hc
    rwa [heq, ← add_mul, hsum, one_mul] at hc
  · rintro y ⟨u,hu,hu'⟩
    have hc : Continuous (fun v : E => (v,u)) := continuous_id.prodMk continuous_const
    have hc' : Continuous (fun v : E => (v,u+t)) := continuous_id.prodMk continuous_const
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Filter.inter_mem
      (hc.continuousAt (mem_interior_iff_mem_nhds.mp hu))
      (hc'.continuousAt (mem_interior_iff_mem_nhds.mp hu'))) ?_)
    exact fun _ h => ⟨u,h.1,h.2⟩

end Topology

/-- Product grid in coordinates adapted to the chord. -/
def grid (Λ : Set E) : Set (E × ℝ) := {p | p.1 ∈ Λ ∧ ∃ k : ℤ, p.2 = k}

private theorem vertical_interval (hK : Convex ℝ K) (ha : (x,a) ∈ K) (hb : (x,b) ∈ K)
    {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) : (x,c) ∈ K := by
  have h : Convex ℝ {r : ℝ | (x,r) ∈ K} := by
    intro u hu w hw p q hp hq he
    have hc := hK (show (x,u) ∈ K from hu) (show (x,w) ∈ K from hw) hp hq he
    change (p • x + q • x, p • u + q • w) ∈ K at hc
    rwa [← add_smul, he, one_smul] at hc
  exact h.ordConnected.out (show a ∈ {r : ℝ | (x,r) ∈ K} from ha) hb ⟨hac,hcb⟩

variable {Λ : Set E} {m : ℕ}

/-- Simultaneous injection on any family of distinct base points. -/
theorem blocks {ι : Type*} {f : ι → E} (hK : Convex ℝ K) (hf : Function.Injective f)
    (h : ∀ i, f i ∈ Λ ∩ level K (m:ℝ)) :
    ∃ g : ι × Fin m → E × ℝ, Function.Injective g ∧
      ∀ p, g p ∈ grid Λ ∩ K ∧ (g p).1 = f p.1 := by
  choose w hw hw' using fun i => (show ∃ u : ℝ, (f i,u) ∈ K ∧ (f i,u+m) ∈ K from (h i).2)
  let g (p : ι × Fin m) := (f p.1, (⌈w p.1⌉ : ℝ) + p.2.val)
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ he
    have hij := hf (show f i = f j from congrArg Prod.fst he)
    subst j
    have hpq : (p.val : ℝ) = q.val := add_left_cancel
      (show (⌈w i⌉ : ℝ) + p.val = (⌈w i⌉ : ℝ) + q.val from congrArg Prod.snd he)
    exact Prod.ext rfl (Fin.ext (by exact_mod_cast hpq))
  · rintro ⟨i,p⟩
    refine ⟨⟨⟨(h i).1, ⌈w i⌉ + p.val, ?_⟩, ?_⟩,rfl⟩
    · rw [Int.cast_add, Int.cast_natCast]
    · apply vertical_interval hK (hw i) (hw' i)
      · exact (Int.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · change (⌈w i⌉ : ℝ) + p.val ≤ w i + m
        have hp : (p.val : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
        linarith [Int.ceil_lt_add_one (w i)]

section Topology

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The injection behind m I(D_m) ≤ I(K), with no finiteness requirement. -/
theorem interior_blocks (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hL : x ∈ level K L) (hm : (m:ℝ) < L) :
    ∃ g : (↥(Λ ∩ interior (level K (m:ℝ)))) × Fin m → E × ℝ, Function.Injective g ∧
      ∀ p, g p ∈ grid Λ ∩ interior K ∧ (g p).1 = p.1.val := by
  apply blocks hK.interior Subtype.val_injective
  intro i
  rw [← level_interior hK hi hL (Nat.cast_nonneg _) hm]
  exact i.property

theorem hollow_level (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hL : x ∈ level K L) (hl : 1 < L) (hh : Disjoint (grid Λ) (interior K)) :
    Disjoint Λ (interior (level K 1)) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  obtain ⟨_,_,hg⟩ := interior_blocks (Λ := Λ) (m := 1) hK hi hL (by simpa using hl)
  have he := (hg (⟨y,hy,by simpa using hy'⟩,0)).1
  exact Set.disjoint_left.mp hh he.1 he.2

end Topology
end Hollow.Chord
assert_kernel_only Hollow.Chord.level_interior
#print axioms Hollow.Chord.level_interior
assert_kernel_only Hollow.Chord.blocks
#print axioms Hollow.Chord.blocks
assert_kernel_only Hollow.Chord.interior_blocks
#print axioms Hollow.Chord.interior_blocks
assert_kernel_only Hollow.Chord.hollow_level
#print axioms Hollow.Chord.hollow_level
