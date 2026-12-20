module

public import TetraStereo.HollowRoof
public import TetraStereo.HollowHeightsGeneric

@[expose] public section

/-! The projections of upper faces have disjoint interiors.
The proof uses only separation at points projecting to the interior. -/
noncomputable section
open Set MeasureTheory AffineMap
namespace Hollow.Roof
open Diameter
variable {d : ℕ} {S : Set (Space d)} {h : Space d → ℝ}
    {f g : Space d →ᵃ[ℝ] ℝ}

def contact (S : Set (Space d)) (h : Space d → ℝ) (f : Space d →ᵃ[ℝ] ℝ) :=
  {x ∈ S | h x = f x}

def faces (S : Set (Space d)) (h : Space d → ℝ) :=
  {T : Set (Space d) | ∃ f : Space d →ᵃ[ℝ] ℝ, (∀ x ∈ S, h x ≤ f x) ∧ contact S h f = T}

theorem combo (f : Space d →ᵃ[ℝ] ℝ) (x y : Space d) {a b : ℝ} (hs : a+b=1) :
    f (a • x+b • y) = a*f x+b*f y := by
  rw [show a=1-b by linarith,← lineMap_apply_module,apply_lineMap,
    lineMap_apply_module,smul_eq_mul,smul_eq_mul]

theorem below_contact (hg : ∀ x ∈ S, h x ≤ g x) :
    ∀ y ∈ convexHull ℝ (contact S h f), f y ≤ g y := by
  suffices convexHull ℝ (contact S h f) ⊆ {y | f y ≤ g y} from fun _ hy => this hy
  apply convexHull_min
  · exact fun x hx => hx.2.ge.trans (hg x hx.1)
  intro x hx y hy a b ha hb hs
  change f _ ≤ g _
  rw [combo f _ _ hs,combo g _ _ hs]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem interiors (S : Set (Space d)) (h : Space d → ℝ) :
    (faces S h).PairwiseDisjoint (fun T => interior (convexHull ℝ T)) := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ ne
  apply disjoint_left.mpr
  intro x hx hy
  have e : f = g := AffineMap.ext_on
    ((isOpen_interior.inter isOpen_interior).affineSpan_eq_top ⟨x,hx,hy⟩)
    fun _ hz => le_antisymm (below_contact hg _ (interior_subset hz.1))
      (below_contact hf _ (interior_subset hz.2))
  exact ne (congrArg (contact S h) e)

theorem tight (hf : ∀ x ∈ S, h x ≤ f x) {p : Space d × ℝ}
    (hp : p ∈ convexHull ℝ ((fun y => (y,h y)) '' S)) (eq : p.2 = f p.1) :
    p.1 ∈ convexHull ℝ (contact S h f) := by
  let T : Set (Space d × ℝ) := {z | z.2 ≤ f z.1 ∧ (z.2 = f z.1 →
    z.1 ∈ convexHull ℝ (contact S h f))}
  have sub : (fun y => (y,h y)) '' S ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hf x hx,fun e => subset_convexHull ℝ _ (show x ∈ contact S h f from ⟨hx,e⟩)⟩
  have ct : Convex ℝ T := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hs
    change a*x.2+b*y.2 ≤ f (a • x.1+b • y.1) ∧
      (a*x.2+b*y.2 = f (a • x.1+b • y.1) → a • x.1+b • y.1 ∈ _)
    rw [combo f _ _ hs]
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left hx.1 ha.le)
      (mul_le_mul_of_nonneg_left hy.1 hb.le),fun e => ?_⟩
    have ex : x.2 = f x.1 := by
      apply hx.1.eq_of_not_lt
      intro bad
      exact e.not_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left bad ha)
        (mul_le_mul_of_nonneg_left hy.1 hb.le))
    have ey : y.2 = f y.1 := by
      apply hy.1.eq_of_not_lt
      intro bad
      exact e.not_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1 ha.le)
        (mul_lt_mul_of_pos_left bad hb))
    exact convex_convexHull ℝ _ (hx.2 ex) (hy.2 ey) ha.le hb.le hs
  exact (convexHull_min sub ct hp).2 eq

theorem cover (hs : S.Finite) (h : Space d → ℝ) :
    interior (convexHull ℝ S) ⊆ ⋃ T ∈ faces S h, convexHull ℝ T := by
  let K := convexHull ℝ ((fun y => (y,h y)) '' S)
  have proj : Prod.fst '' K = convexHull ℝ S := by
    change (LinearMap.fst ℝ (Space d) ℝ) '' K = _
    unfold K
    rw [LinearMap.image_convexHull,image_image]
    simp
  intro x hx
  rw [← proj] at hx
  obtain ⟨f,hx',bd⟩ := ceiling ((hs.image (fun y => (y,h y))).isCompact_convexHull ℝ) (convex_convexHull ℝ _) hx
  have u : ∀ y ∈ S, h y ≤ f y :=
    fun y hy => bd _ (subset_convexHull ℝ _ (mem_image_of_mem _ hy))
  exact mem_biUnion ⟨f,u,rfl⟩ (tight u hx' rfl)

end Hollow.Roof
assert_kernel_only Hollow.Roof.combo
assert_kernel_only Hollow.Roof.below_contact
assert_kernel_only Hollow.Roof.interiors
assert_kernel_only Hollow.Roof.tight
assert_kernel_only Hollow.Roof.cover
#print axioms Hollow.Roof.cover
