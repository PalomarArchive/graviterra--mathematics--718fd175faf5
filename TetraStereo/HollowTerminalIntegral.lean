module

public import TetraStereo.HollowContactEquality

@[expose] public section

/-! Integrality of the two affine endpoint functions at terminal equality,
and the possible height profiles over a one-dimensional terminal base. -/

noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter

variable {k : ℕ} {K S : Set (Space k × Space 1)} {G : ℝ}
    {l u : Space k →ᵃ[ℝ] ℝ} {z : ℤ}

theorem terminal_integral (fs : S.Finite)
    (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ p.2 ∈ Lattice 1) (ke : K = convexHull ℝ S)
    (hi : (0:Space k) ∈ interior (base K)) (kp : 0 < k)
    (eq : (k.factorial:ℝ)*volume.real (base K) = G)
    (big : G^2 ≤ ((k+1).factorial:ℝ)*volume.real K)
    (lz : l 0 = z) (uz : u 0 = (z:ℝ)+1)
    (row : ∀ x ∈ base K, fibre K x = {t | t 0 ∈ Icc (l x) (u x)} ∧ mass K x = u x-l x) :
    (∀ x ∈ Lattice k, ∃ m : ℤ, l x = m) ∧ (∀ x ∈ Lattice k, ∃ m : ℤ, u x = m) := by
  have hk : IsCompact K := by rw [ke]; exact fs.isCompact_convexHull ℝ
  let h := u-l
  have e : h 0 = 1 := by change u 0-l 0 = 1; rw [lz,uz]; ring
  have nn : ∀ x ∈ base K, 0 ≤ h x := fun x hx =>
    le_trans (show 0 ≤ mass K x from measureReal_nonneg) (row x hx).2.le
  have vol : volume.real K = ∫ y in base K, h y := by
    rw [fubini hk]
    exact setIntegral_congr_fun (hk.image continuous_fst).measurableSet fun x hx => (row x hx).2
  have sharp := universal_cap_integral kp fs lat ke hi h e nn (by rwa [eq,←vol])
  let f : Space 1 →ₗ[ℝ] ℝ := LinearMap.proj 0
  have lo (x) (hx : x ∈ base K) : l x ≤ u x := sub_nonneg.mp (nn x hx)
  have mem (x) (y) (hy : y ∈ fibre K x) : y 0 ∈ Icc (l x) (u x) :=
    by rw [(row x ⟨(x,y),hy,rfl⟩).1] at hy; exact hy
  have fl : ∀ y ∈ Lattice 1, ∃ m : ℤ, f y = m := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w 0,rfl⟩
  have neg : ∀ y ∈ Lattice 1, ∃ m : ℤ, (-f) y = m := by
    intro y hy
    obtain ⟨m,hm⟩ := fl _ hy
    exact ⟨-m,by simp [hm]⟩
  constructor
  · have s := sharp (-f) neg (-l) ⟨-z,by simp [lz]⟩
      (fun x y hy => neg_le_neg (mem x y hy).1)
      (fun x hx => ⟨fun _ => l x,by rw [(row x hx).1];exact ⟨le_rfl,lo x hx⟩,rfl⟩)
    intro x hx
    obtain ⟨m,hm⟩ := s x hx
    change -l x = m at hm
    exact ⟨-m,by rw [Int.cast_neg,← hm,neg_neg]⟩
  exact sharp f fl u ⟨z+1,by push_cast;exact uz⟩ (fun x y hy => (mem x y hy).2)
    (fun x hx => ⟨fun _ => u x,by rw [(row x hx).1];exact ⟨lo x hx,le_rfl⟩,rfl⟩)

theorem terminal_height_sum {b h : Space 1 →ᵃ[ℝ] ℝ} {y v : Space 1}
    (b0 : b 0 = 1) (by' : b y = 2) (bv : b v = 0) (h0 : h 0 = 1) :
    h y + h v = 2 := by
  let e : Space 1 := fun _ => 1
  have val (p : Space 1 →ᵃ[ℝ] ℝ) (x : Space 1) : p x - p 0 = x 0 * p.linear e := by
    have t : p.linear (x-0) = p x - p 0 := p.linear_apply_vsub x 0
    have id : x-0 = x 0 • e := by
      ext i
      rw [Subsingleton.elim i (0:Fin 1)]
      simp [e]
    rw [← t,id,map_smul,smul_eq_mul]
  have m := val b y
  have n := val b v
  rw [by',b0] at m
  rw [bv,b0] at n
  have nz : b.linear e ≠ 0 := by intro z; rw [z,mul_zero] at m; norm_num at m
  have sum : y 0 + v 0 = 0 := by
    apply mul_right_cancel₀ nz
    rw [add_mul,zero_mul,← m,← n]
    norm_num
  have hz : (y 0 + v 0)*h.linear e = 0*h.linear e := congrArg (· * h.linear e) sum
  rw [add_mul,zero_mul,← val h y,← val h v,h0] at hz
  linarith

theorem terminal_height_cases {Q : Set (Space 1)} {y : Space 1} {v : Fin 1 → Space 1}
    (hy : y ∈ Lattice 1) (hv : ∀ i, v i ∈ Lattice 1)
    (q : Q = convexHull ℝ (insert y (range v))) (h : Space 1 →ᵃ[ℝ] ℝ)
    (int : ∀ x ∈ Lattice 1, ∃ m : ℤ, h x = m) (nn : ∀ x ∈ Q, 0 ≤ h x)
    (sum : h y + h (v 0) = 2) :
    h y = 2 ∨ h (v 0) = 2 ∨ ∀ x ∈ Q, h x = 1 := by
  obtain ⟨m,hm⟩ := int y hy
  obtain ⟨n,hn⟩ := int _ (hv 0)
  rw [hm,hn] at sum
  rw [q] at nn ⊢
  have pm := nn y (subset_convexHull ℝ _ (mem_insert _ _))
  have pn := nn (v 0) (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self _)))
  have e : m+n = 2 := by exact_mod_cast sum
  have mm : 0 ≤ m := by rw [hm] at pm; exact_mod_cast pm
  have mn : 0 ≤ n := by rw [hn] at pn; exact_mod_cast pn
  rcases (show m=2 ∨ n=2 ∨ (m=1 ∧ n=1) by omega) with a|a|⟨a,b⟩
  · exact Or.inl (by rw [hm,a];norm_num)
  · exact Or.inr (Or.inl (by rw [hn,a];norm_num))
  refine Or.inr (Or.inr ?_)
  have sub : insert y (range v) ⊆ h ⁻¹' ({1}:Set ℝ) := by
    refine insert_subset (show h y = 1 by rw [hm,a];norm_num) ?_
    rintro _ ⟨i,rfl⟩
    change h (v i) = 1
    rw [Subsingleton.elim i (0:Fin 1),hn,b]
    norm_num
  exact fun _ hx => convexHull_min sub ((convex_singleton (1:ℝ)).affine_preimage h) hx

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_integral
assert_kernel_only Hollow.Marked.terminal_height_sum
assert_kernel_only Hollow.Marked.terminal_height_cases
#print axioms Hollow.Marked.terminal_integral
#print axioms Hollow.Marked.terminal_height_cases

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {K : Set (Space k × Space 1)}
    {l u : Space k →ᵃ[ℝ] ℝ} {z : ℤ}

/-- Constant unit height is impossible if each rank-one lattice quotient
has an interior lattice point. The obstructing quotient subtracts the
integral linear part of the lower affine endpoint. -/
theorem terminal_not_flat
    (proj : ∀ F : (Space k × Space 1) →ₗ[ℝ] Space 1,
      F '' (Lattice k ×ˢ Lattice 1) = Lattice 1 →
      ∃ w ∈ Lattice 1, w ∈ interior (F '' K))
    (lz : l 0 = z) (il : ∀ x ∈ Lattice k, ∃ n : ℤ, l x = n)
    (row : ∀ x ∈ base K, fibre K x = {t | t 0 ∈ Icc (l x) (u x)} ∧ mass K x = u x-l x) :
    ¬ ∀ x ∈ base K, u x-l x = 1 := by
  intro flat
  let F : (Space k × Space 1) →ₗ[ℝ] Space 1 :=
    LinearMap.snd ℝ _ _ - LinearMap.pi (fun _ => l.linear.comp (LinearMap.fst ℝ _ _))
  have value (p : Space k × Space 1) (i) : F p i = p.2 i - (l p.1-z) := by
    have e : l.linear (p.1-0) = l p.1-l 0 := l.linear_apply_vsub p.1 0
    rw [sub_zero,lz] at e
    change p.2 i - l.linear p.1 = _
    rw [e]
  have onto : F '' (Lattice k ×ˢ Lattice 1) = Lattice 1 := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      obtain ⟨m,hm⟩ := il _ hx
      obtain ⟨w,hw⟩ := hy
      refine ⟨fun i => w i - (m-z),?_⟩
      ext i
      rw [value]
      change _ = y i - (l x-z)
      change (fun i => (w i : ℝ)) = y at hw
      rw [hm,←hw]
      exact (Int.cast_sub _ _).trans (by rw [Int.cast_sub])
    intro w hw
    refine ⟨(0,w),⟨⟨0,by ext; simp⟩,hw⟩,?_⟩
    ext i
    rw [value]
    simp [lz]
  obtain ⟨w,⟨n,rfl⟩,inner⟩ := proj F onto
  let g : Space 1 → ℝ := fun x => x 0
  have sub : F '' K ⊆ g ⁻¹' Icc (z:ℝ) ((z:ℝ)+1) := by
    rintro _ ⟨⟨x,y⟩,hy,rfl⟩
    have hx : x ∈ base K := ⟨(x,y),hy,rfl⟩
    have mem : y ∈ fibre K x := hy
    rw [(row x hx).1] at mem
    change y 0 ∈ Icc (l x) (u x) at mem
    change F (x,y) 0 ∈ Icc _ _
    rw [value]
    change y 0 - (l x-z) ∈ Icc _ _
    constructor <;> linarith only [mem.1,mem.2,flat x hx]
  have op : IsOpenMap g := (Homeomorph.funUnique (Fin 1) ℝ).isOpenMap
  have inside := op.interior_preimage_subset_preimage_interior (interior_mono sub inner)
  rw [interior_Icc] at inside
  have lo : z < n 0 := by exact_mod_cast (show (z:ℝ) < (n 0:ℝ) from inside.1)
  have hi : n 0 < z+1 := by exact_mod_cast (show (n 0:ℝ) < (z:ℝ)+1 from inside.2)
  omega

/-- The rank-one projected interior condition in shifted split coordinates. -/
theorem split_rank_one {d : ℕ} {P : Set (Space d)} (p : Simplex.MaximalPoly 1 P)
    (hd : 1 < d) (e : Space d ≃ₗ[ℝ] (Space k × Space 1))
    (grid : e '' Lattice d = Lattice k ×ˢ Lattice 1)
    {a : Space k} (lat : a ∈ Lattice k)
    (pull : ∀ u : (Space k × Space 1) →ₗ[ℝ] Space 1,
      u '' K = (u (a,0) + ·) ⁻¹' ((u.comp e.toLinearMap) '' P))
    (F : (Space k × Space 1) →ₗ[ℝ] Space 1)
    (onto : F '' (Lattice k ×ˢ Lattice 1) = Lattice 1) :
    ∃ w ∈ Lattice 1, w ∈ interior (F '' K) := by
  have ov : (F.comp e.toLinearMap) '' Lattice d = Lattice 1 := by
    rw [← onto,← grid,image_image]
    rfl
  obtain ⟨w,hw,inside⟩ := p.projection _ ov hd
  have hz : F (a,0) ∈ Lattice 1 := by
    rw [← onto]
    exact mem_image_of_mem F (show (a,(0:Space 1)) ∈ Lattice k ×ˢ Lattice 1 from
      ⟨lat,⟨0,by ext; simp⟩⟩)
  refine ⟨w-F (a,0), Simplex.lattice_sub hw hz,?_⟩
  rw [pull]
  apply preimage_interior_subset_interior_preimage (continuous_const.add continuous_id')
  change F (a,0) + (w-F (a,0)) ∈ interior ((F.comp e.toLinearMap) '' P)
  simpa using inside

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_not_flat
assert_kernel_only Hollow.Marked.split_rank_one
#print axioms Hollow.Marked.terminal_not_flat
#print axioms Hollow.Marked.split_rank_one

namespace Hollow.Marked
open Diameter

theorem terminal_triangle {K : Set (Space 1 × Space 1)} {z : ℤ}
    {y : Space 1} {v : Fin 1 → Space 1} {b l u : Space 1 →ᵃ[ℝ] ℝ}
    (proj : ∀ F : (Space 1 × Space 1) →ₗ[ℝ] Space 1,
      F '' (Lattice 1 ×ˢ Lattice 1) = Lattice 1 →
      ∃ w ∈ Lattice 1, w ∈ interior (F '' K))
    (hy : y ∈ Lattice 1) (hv : ∀ i, v i ∈ Lattice 1)
    (q : base K = convexHull ℝ (insert y (range v)))
    (b0 : b 0 = 1) (apex : b y = 2) (bv : ∀ i, b (v i) = 0)
    (lz : l 0 = z) (uz : u 0 = (z:ℝ)+1)
    (row : ∀ x ∈ base K, fibre K x = {t | t 0 ∈ Icc (l x) (u x)} ∧ mass K x = u x-l x)
    (il : ∀ x ∈ Lattice 1, ∃ n : ℤ, l x = n)
    (iu : ∀ x ∈ Lattice 1, ∃ n : ℤ, u x = n) :
    (u y-l y = 2 ∧ u (v 0)-l (v 0) = 0) ∨
    (u y-l y = 0 ∧ u (v 0)-l (v 0) = 2) := by
  let h := u-l
  have h0 : h 0 = 1 := by change u 0-l 0 = 1;rw [lz,uz];ring
  have nn : ∀ x ∈ base K, 0 ≤ h x := fun x hx =>
    le_trans (show 0 ≤ mass K x from measureReal_nonneg) (row x hx).2.le
  have hi : ∀ x ∈ Lattice 1, ∃ n : ℤ, h x = n := by
    intro x hx
    obtain ⟨a,ha⟩ := iu x hx
    obtain ⟨c,hc⟩ := il x hx
    exact ⟨a-c,show u x-l x = _ by rw [ha,hc,Int.cast_sub]⟩
  have sum := terminal_height_sum b0 apex (bv 0) h0
  change (h y = 2 ∧ h (v 0) = 0) ∨ (h y = 0 ∧ h (v 0) = 2)
  rcases terminal_height_cases hy hv q h hi nn sum with a|a|flat
  · exact Or.inl ⟨a,by linarith⟩
  · exact Or.inr ⟨by linarith,a⟩
  exact (terminal_not_flat proj lz il row flat).elim

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_triangle
#print axioms Hollow.Marked.terminal_triangle
