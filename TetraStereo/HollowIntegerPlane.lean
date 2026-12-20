module

public import TetraStereo.HollowProjections
public import TetraStereo.HollowProjection

@[expose] public section

/-!
# Width of a hollow lattice polygon

In coordinates adapted to a longest lattice chord of length L, any horizontal
gap w ≥ 3 forces w = 3 and L = 3/2. The ordinate difference then misses every
multiple of three by at least 3/2. An integral difference cannot do this.
-/
open Set
open scoped Pointwise
namespace Hollow.Diameter
open Chord

variable {n : ℕ} {K : Set (Space n)}

/-- Values of a linear form at two points can be spread at least as far apart
by choosing lattice points of the polytope. -/
theorem lattice_pair (p : Simplex.LatticePolytope K) (f : Space n →ₗ[ℝ] ℝ)
    {x y : Space n} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ a ∈ K ∩ Lattice n, ∃ b ∈ K ∩ Lattice n, f y - f x ≤ f b - f a := by
  obtain ⟨S,_,lat,rfl⟩ := p
  have lo : ∃ a ∈ S, f a ≤ f x := by
    by_contra! h
    have sub : S ⊆ f ⁻¹' Ioi (f x) := fun a ha => h a ha
    exact lt_irrefl (f x) (convexHull_min sub ((convex_Ioi _).linear_preimage f) hx)
  have hi : ∃ b ∈ S, f y ≤ f b := by
    by_contra! h
    have sub : S ⊆ f ⁻¹' Iio (f y) := fun b hb => h b hb
    exact lt_irrefl (f y) (convexHull_min sub ((convex_Iio _).linear_preimage f) hy)
  obtain ⟨a,ha,fa⟩ := lo
  obtain ⟨b,hb,fb⟩ := hi
  exact ⟨a,⟨subset_convexHull ℝ S ha,lat ha⟩,b,⟨subset_convexHull ℝ S hb,lat hb⟩,
    sub_le_sub fb fa⟩

variable {P : Set (Space 2)} {e : Auto 2} {L : ℝ} {B : Set (Space 1 × ℝ)}

/-- A pair with integral vertical displacement cannot have horizontal gap three
or greater. No integrality of the body itself is required. -/
theorem Split.integer_gap_lt_three (h : Split P e L B)
    {a b : Space 1 × ℝ} (ha : a ∈ B) (hb : b ∈ B) {t : ℤ}
    (ht : b.2 - a.2 = (t : ℝ)) : b.1 0 - a.1 0 < 3 := by
  by_contra! wide
  let w := b.1 0 - a.1 0
  have big : 3 ≤ w := wide
  have displacement : b.1 - a.1 = w • (1 : Space 1) := by
    ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp [w]
  obtain ⟨x,hx⟩ := h.attained
  have one : (1 : Space 1) ∈ Lattice 1 := ⟨fun _ => 1,by ext; simp⟩
  have lift := h.lift _ one one_ne_zero
  have lo : a.1 ∈ level B 0 := level_zero ▸ mem_image_of_mem Prod.fst ha
  have hi : a.1 + w • (1 : Space 1) ∈ level B 0 := by
    rw [← displacement,add_sub_cancel,level_zero]
    exact mem_image_of_mem _ hb
  have bound : w ≤ 2*L := by
    have d := diameter h.convex h.pos hx lift lo hi
    rwa [mul_zero,sub_zero,max_eq_right (show L ≤ 2*L by linarith [h.pos])] at d
  have long : 1 < L := by linarith only [big,bound]
  have horizontal_bound : (1-1/L)*w ≤ 1 := by
    obtain ⟨u,hu,hu'⟩ := hx
    have atL : x 0 ∈ level (realPlane '' B) L := ⟨u,⟨_,hu,rfl⟩,⟨_,hu',rfl⟩⟩
    have ih : realPlane '' interior B = interior (realPlane '' B) :=
      realPlane.toContinuousLinearEquiv.toHomeomorph.image_interior B
    exact horizontal (h.convex.linear_image realPlane.toLinearMap) (ih ▸ h.full.image realPlane)
      (realPlane_hollow h.hollow) long atL (mem_image_of_mem _ (mem_image_of_mem realPlane ha))
      (mem_image_of_mem _ (mem_image_of_mem realPlane hb))
  have short : L ≤ 3/2 := by
    have aux : (1-1/L)*3 ≤ 1 := (mul_le_mul_of_nonneg_left big
      (sub_nonneg.mpr ((div_le_one h.pos).mpr long.le))).trans horizontal_bound
    have lp := h.pos
    field_simp at aux
    linarith only [aux]
  have eq : w = 3 := by linarith only [big,bound,short]
  have diff : ((3:ℝ) • (1 : Space 1),(t : ℝ)) ∈ B - B :=
    ⟨b,hb,a,ha,Prod.ext (by rw [← eq]; exact displacement) ht⟩
  let k := (t+1)/3
  have near : |(3:ℝ)*k - t| ≤ 1 := by
    have l : -(1:ℤ) ≤ 3*k - t := by unfold k; omega
    have r : 3*k - t ≤ (1:ℤ) := by unfold k; omega
    exact abs_le.mpr ⟨by exact_mod_cast l,by exact_mod_cast r⟩
  linarith only [short,near,integer_gap h.convex h.pos hx lift diff k]

/-- The quotient across a longest primitive chord has width at most two. -/
theorem integer_plane_width (p : Simplex.LatticePolytope P) (full : (interior P).Nonempty)
    (hol : Disjoint (Lattice 2) (interior P)) :
    ∃ f : Space 2 →ₗ[ℝ] ℝ, f '' Lattice 2 = range Int.cast ∧
      ∀ x ∈ P, ∀ y ∈ P, f y - f x ≤ 2 := by
  obtain ⟨e,l,B,h⟩ := split (n := 1) p.compact p.convex full hol
  let u := (LinearMap.proj (0 : Fin 1) : Space 1 →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ (Space 1) ℝ)
  let f := u.comp (adapted e).toLinearMap
  have onto : f '' Lattice 2 = range Int.cast := by
    change (fun x => u (adapted e x)) '' Lattice 2 = _
    rw [← image_image,adapted_lattice h.integral]
    ext t
    constructor
    · rintro ⟨⟨_,v⟩,⟨⟨z,rfl⟩,_⟩,rfl⟩
      exact ⟨z 0,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(fun _ => z,0),⟨⟨fun _ => z,rfl⟩,0,by simp⟩,rfl⟩
  refine ⟨f,onto,fun x hx y hy => ?_⟩
  obtain ⟨a,⟨ha,za⟩,b,⟨hb,zb⟩,gap⟩ := lattice_pair p f hx hy
  obtain ⟨r,hr⟩ := ((adapted_grid h.integral a).mpr za).2
  obtain ⟨s,hs⟩ := ((adapted_grid h.integral b).mpr zb).2
  have aB : adapted e a ∈ B := h.image ▸ mem_image_of_mem _ ha
  have bB : adapted e b ∈ B := h.image ▸ mem_image_of_mem _ hb
  have lt : f b - f a < 3 :=
    h.integer_gap_lt_three aB bB (t := s-r) (by rw [Int.cast_sub,hr,hs])
  obtain ⟨m,hm⟩ := (show f a ∈ range Int.cast by rw [← onto]; exact mem_image_of_mem _ za)
  obtain ⟨n,hn⟩ := (show f b ∈ range Int.cast by rw [← onto]; exact mem_image_of_mem _ zb)
  apply gap.trans
  rw [← hm,← hn] at lt ⊢
  have z : n - m < 3 := by exact_mod_cast lt
  exact_mod_cast (show n - m ≤ 2 by omega)

theorem integer_plane (p : Simplex.LatticePolytope P) (full : (interior P).Nonempty)
    (hol : Disjoint (Lattice 2) (interior P)) : ¬ WidthAt P 3 := by
  intro wide
  obtain ⟨f,hf,le⟩ := integer_plane_width p full hol
  obtain ⟨a,ha,b,hb,gap⟩ := wide f hf
  linarith only [gap,le a ha b hb]

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.lattice_pair
assert_kernel_only Hollow.Diameter.Split.integer_gap_lt_three
assert_kernel_only Hollow.Diameter.integer_plane_width
assert_kernel_only Hollow.Diameter.integer_plane
#print axioms Hollow.Diameter.lattice_pair
#print axioms Hollow.Diameter.Split.integer_gap_lt_three
#print axioms Hollow.Diameter.integer_plane_width
#print axioms Hollow.Diameter.integer_plane
