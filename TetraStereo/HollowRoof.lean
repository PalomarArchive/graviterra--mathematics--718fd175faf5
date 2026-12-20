module

public import TetraStereo.HollowProjections
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

/-! Upper faces of a finite lifting cover the interior of the projected
polytope. The vertical direction is excluded by a strict interior witness. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Roof
open Diameter
variable {d : ℕ} {K : Set (Space d × ℝ)} {x : Space d}

def below (K : Set (Space d × ℝ)) : Set (Space d × ℝ) :=
  {p | ∃ a, (p.1,a) ∈ K ∧ p.2 ≤ a}

theorem convex_below (cv : Convex ℝ K) : Convex ℝ (below K) := by
  rintro x ⟨a,ha,le⟩ y ⟨b,hb,lb⟩ s t hs ht h
  exact ⟨s*a+t*b,cv ha hb hs ht h,
    add_le_add (mul_le_mul_of_nonneg_left le hs) (mul_le_mul_of_nonneg_left lb ht)⟩

theorem ceiling (hk : IsCompact K) (cv : Convex ℝ K)
    (hx : x ∈ interior (Prod.fst '' K)) :
    ∃ g : Space d →ᵃ[ℝ] ℝ, (x,g x) ∈ K ∧ ∀ p ∈ K, p.2 ≤ g p.1 := by
  obtain ⟨⟨y,u⟩,hy,eq⟩ := interior_subset hx
  change y = x at eq
  subst y
  obtain ⟨p,_,lo⟩ := hk.exists_isMinOn ⟨_,hy⟩ continuous_snd.continuousOn
  have inner : (x,p.2-1) ∈ interior (below K) := by
    have hx' : (x,p.2-1) ∈ interior (Prod.fst '' K) ×ˢ Iio p.2 :=
      ⟨hx,show p.2-1 < p.2 from sub_lt_self p.2 zero_lt_one⟩
    refine interior_maximal ?_ (isOpen_interior.prod isOpen_Iio) hx'
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    obtain ⟨⟨w,b⟩,hb,eq⟩ := interior_subset hz
    change w = z at eq
    subst w
    exact ⟨b,hb,(le_of_lt hv).trans (lo hb)⟩
  have hc := hk.inter_right (isClosed_singleton (x := x) |>.preimage
    (continuous_fst : Continuous (Prod.fst : Space d × ℝ → Space d)))
  obtain ⟨⟨y,t⟩,⟨ht,he⟩,top⟩ := hc.exists_isMaxOn ⟨(x,u),hy,rfl⟩ continuous_snd.continuousOn
  change y = x at he
  subst y
  have notin : (x,t) ∉ interior (below K) := by
    intro mem
    obtain ⟨a,ha,h⟩ := (continuous_const.prodMk continuous_id :
      Continuous fun r : ℝ => (x,r)).tendsto t |>.eventually_mem
        (mem_interior_iff_mem_nhds.mp mem) |>.exists_gt
    obtain ⟨b,hb,le⟩ := h
    exact ha.not_ge (le.trans (top (show (x,b) ∈ K ∩ Prod.fst ⁻¹' {x} from ⟨hb,rfl⟩)))
  have cb := convex_below cv
  obtain ⟨f,sep⟩ := geometric_hahn_banach_open_point cb.interior isOpen_interior notin
  have closed := closure_minimal (show interior (below K) ⊆ {a | f a ≤ f (x,t)}
    from fun a ha => (sep a ha).le) (isClosed_le f.continuous continuous_const)
  rw [cb.closure_interior_eq_closure_of_nonempty_interior ⟨_,inner⟩] at closed
  have bd (p : Space d × ℝ) (hp : p ∈ K) : f p ≤ f (x,t) :=
    closed (subset_closure (show p ∈ below K from ⟨p.2,hp,le_rfl⟩))
  let a := f (0,1)
  let l := f.toLinearMap.comp (LinearMap.inl ℝ (Space d) ℝ)
  have expansion (y : Space d) (v : ℝ) : f (y,v) = l y + v*a := by
    rw [show (y,v) = (y,0) + v • ((0,1) : Space d × ℝ) by simp,map_add,map_smul]
    rfl
  have big : p.2-1 < t := by
    obtain ⟨b,hb,le⟩ := interior_subset inner
    exact (sub_lt_self _ zero_lt_one).trans_le ((lo hb).trans
      (top (show (x,b) ∈ K ∩ Prod.fst ⁻¹' {x} from ⟨hb,rfl⟩)))
  have pos : 0 < a := by
    have s := sep _ inner
    rw [expansion,expansion] at s
    by_contra! e
    linarith only [s,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr big.le) e]
  let g : Space d →ᵃ[ℝ] ℝ := a⁻¹ • (AffineMap.const ℝ (Space d) (f (x,t)) - l.toAffineMap)
  have eval (y : Space d) : g y = (f (x,t)-l y)/a := by
    rw [div_eq_inv_mul]
    rfl
  refine ⟨g,?_,?_⟩
  · rw [eval,expansion,add_sub_cancel_left,mul_div_cancel_right₀ _ pos.ne']
    exact ht
  rintro ⟨y,b⟩ hb
  have le := bd _ hb
  rw [expansion] at le
  rw [eval,le_div_iff₀ pos]
  exact le_sub_iff_add_le'.mpr le

end Hollow.Roof
assert_kernel_only Hollow.Roof.convex_below
assert_kernel_only Hollow.Roof.ceiling
#print axioms Hollow.Roof.ceiling
