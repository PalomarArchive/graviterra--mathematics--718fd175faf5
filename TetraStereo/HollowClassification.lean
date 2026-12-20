module

public import TetraStereo.HollowLiftExample
public import TetraStereo.HollowBaseMap
public import TetraStereo.HollowPivotRigidity
public import TetraStereo.HollowTerminalIntegral
public import TetraStereo.HollowUnitExclusion
public import TetraStereo.HollowPeakHeight

@[expose] public section

/-! Equality classification, including the interval and the planar case. -/
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k : ℕ} {P : Set (Space (k+1))}

theorem axis_neg {B : Space k →ᵃ[ℝ] Space k}
    (lat : B '' Lattice k = Lattice k)
    (sur : Function.Surjective B) :
    (-B) '' Lattice k = Lattice k ∧ Function.Surjective (-B) := by
  have flip (x : Space k) (hx : x ∈ Lattice k) : -x ∈ Lattice k := by
    simpa [Simplex.lattice] using Simplex.lattice_sub (show (0:Space k) ∈ Lattice k from ⟨0,by ext; simp⟩) hx
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact flip _ (show B x ∈ Lattice k by rw [← lat]; exact mem_image_of_mem _ hx)
    intro x hx
    obtain ⟨y,hy,h⟩ := show -x ∈ B '' Lattice k by rw [lat]; exact flip x hx
    exact ⟨y,hy,show -B y = x by rw [h,neg_neg]⟩
  intro x
  obtain ⟨y,hy⟩ := sur (-x)
  exact ⟨y,show -B y = x by rw [hy,neg_neg]⟩

theorem interval_standard {I : Set (Space 1)} (p : Simplex.MaximalPoly 1 I)
    (big : (1:ℝ) ≤ volume.real I) : Standard (k := 0) I := by
  have hol : Disjoint (Lattice 1) (interior I) :=
    disjoint_left.mpr fun z hz => by simpa using p.2.2.1 z hz
  obtain ⟨le,rigid⟩ := terminal_interval p.1.compact p.1.convex (p.2.1.mono interior_subset) hol
  obtain ⟨z,hz⟩ := rigid (le.antisymm big)
  let t : Space 1 := fun _ => (z:ℝ)
  have ht : t ∈ Lattice 1 := ⟨fun _ => z,rfl⟩
  let A := AffineEquiv.constVAdd ℝ (Space 1) t
  apply standard_of_inclusion (k := 0) p A.toAffineMap A.surjective
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact Simplex.lattice_add ht hx
    intro x hx
    exact ⟨x-t,Simplex.lattice_sub hx ht,show t + (x-t) = x by abel⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [hz]
  change (z:ℝ) + x 0 ∈ Icc (z:ℝ) (z+1)
  have h : x 0 ≤ 1 := by
    simpa [Simplex.gauge,Simplex.axes,f] using hx.2
  exact ⟨le_add_of_nonneg_right (hx.1 0),add_le_add le_rfl h⟩

theorem classify (kp : 1 ≤ k) (p : Simplex.MaximalPoly 1 P)
    (big : (f 1 k:ℝ)^2 ≤ ((k+1).factorial:ℝ)*volume.real P) :
    Standard P := by
  have r : HasRank P k := last_rank (by omega) p big
  obtain ⟨_,_,g,onto,a,el⟩ := r
  obtain ⟨b,hb,hg⟩ := show a ∈ g '' Lattice (k+1) by rw [onto]; exact el.1
  obtain ⟨e,he,grid,vol⟩ := split_projection g onto
  let Q := move P b
  let K := e '' Q
  have pq := move_poly p.1 hb
  have hi : e '' interior Q = interior K := e.toContinuousLinearEquiv.toHomeomorph.image_interior Q
  have ff : (interior K).Nonempty := by
    rw [← hi]
    have fq : (interior Q).Nonempty := by unfold Q; rw [move_interior]; exact p.2.1.image _
    exact fq.image _
  have hh : Disjoint (Lattice k ×ˢ Lattice 1) (interior K) := by
    rw [← hi,← grid,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (move_hollow p hb) hx (e.injective eq ▸ hy)
  have be : base K = g '' Q := by simp only [K,base,image_image,he]
  have ee : Eligible (base K) 0 := by rw [be,show Q = move P b from rfl,move_image,hg]; exact el.zero
  have pp : Simplex.LatticePolytope (base K) := by rw [be]; exact lattice_image pq g onto
  have bb : volume.real K = volume.real P := by
    change (volume (e '' Q)).toReal = _
    rw [vol]
    exact move_vol P b
  have hk : IsCompact K := pq.compact.image e.toContinuousLinearEquiv.continuous
  have cv : Convex ℝ K := pq.convex.linear_image e.toLinearMap
  have bk : (f 1 k:ℝ)^2 ≤ ((k+1).factorial:ℝ)*volume.real K := by rwa [bb]
  obtain ⟨eq,y,hy,v,hv,q,unit,_,c,c0,apex,zero,marks,l,u,z,lz,uz,row⟩ :=
    terminal_pivot hk cv ff hh kp pp ee.2.1 ee.2.2 bk
  obtain ⟨S,fs,ls,qs⟩ := pq
  have lat : ∀ x ∈ e '' S, x.1 ∈ Lattice k ∧ x.2 ∈ Lattice 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact show e x ∈ Lattice k ×ˢ Lattice 1 by rw [← grid]; exact mem_image_of_mem _ (ls hx)
  have ke : K = convexHull ℝ (e '' S) := by
    change e '' move P b = _
    rw [← qs]
    exact e.toLinearMap.image_convexHull S
  obtain ⟨li,ui⟩ := terminal_integral (fs.image _) lat ke ee.2.1 kp eq bk lz uz row
  obtain ⟨a,_,rel,tot,σ,rigid⟩ := apex_rigidity ee.2.1 q hy hv unit c zero marks apex
  obtain ⟨B,by0,axes,Bgrid,Bij,_⟩ := base_map hv unit rel tot σ rigid
  let h := u-l
  have h0 : h 0 = 1 := by change u 0 - l 0 = 1; rw [uz,lz]; ring
  have nn : ∀ x ∈ base K, 0 ≤ h x := fun x hx =>
    le_trans (show 0 ≤ mass K x from measureReal_nonneg) (row x hx).2.le
  have ys : y ∈ base K := by rw [q]; exact subset_convexHull ℝ _ (mem_insert _ _)
  have vs (i) : v i ∈ base K := by
    rw [q]; exact subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self i))
  have done (peak : h y = f 1 k) : Standard P := by
    apply lift_example p hb e grid (K := K) rfl Bij.2 Bgrid li
    apply vertical_inclusion cv row
    · rwa [by0]
    · rw [by0]; exact peak
    intro i
    rw [axes]
    exact vs _
  rcases kp.eq_or_lt with one | ge
  · subst k
    have f2 : (f 1 1:ℝ) = 2 := by norm_num [f]
    rw [f2] at apex
    have sum := terminal_height_sum c0 apex (zero 0) h0
    have int (x : Space 1) (hx : x ∈ Lattice 1) : ∃ m : ℤ, h x = m := by
      obtain ⟨r,hr⟩ := ui x hx
      obtain ⟨s,hs⟩ := li x hx
      exact ⟨r-s,by change u x-l x = _; rw [hr,hs,Int.cast_sub]⟩
    rcases terminal_height_cases hy hv q h int nn sum with hit|hit|flat
    · exact done (hit.trans f2.symm)
    · obtain ⟨ng,ns⟩ := axis_neg Bgrid Bij.2
      have aa : a 0 = 1 := by
        norm_num [f] at tot
        omega
      have vy : y + v 0 = 0 := by simpa [aa] using rel
      have ny : -y = v 0 := by rw [← neg_eq_iff_add_eq_zero.mpr vy]
      have nv : -v 0 = y := by rw [← ny,neg_neg]
      have ev : (-B) 0 = v 0 := by change -B 0 = _; rw [by0,ny]
      apply lift_example p hb e grid (K := K) rfl ns ng li
      apply vertical_inclusion cv row
      · rw [ev]; exact vs _
      · rw [ev,f2]; exact hit
      intro i
      change -B _ ∈ base K
      rw [axes,Subsingleton.elim (σ i) 0,nv]
      exact ys
    apply (unit_exclusion kp p e grid hb (K := K) rfl l li ?_).elim
    intro x t ht
    have hx : x ∈ base K := ⟨(x,t),ht,rfl⟩
    have ht' : t ∈ fibre K x := ht
    rw [(row x hx).1] at ht'
    have eqh : u x-l x = 1 := flat x hx
    exact ⟨ht'.1,ht'.2.trans (by linarith)⟩
  have vol : volume.real K = ∫ y in base K, h y := by
    rw [fubini hk]
    exact setIntegral_congr_fun pp.compact.measurableSet fun x hx => (row x hx).2
  exact done (peak_height ge ee.2.1 q eq a rel tot σ rigid h h0 nn (by rwa [←vol]))

end Hollow.Marked
assert_kernel_only Hollow.Marked.axis_neg
assert_kernel_only Hollow.Marked.interval_standard
assert_kernel_only Hollow.Marked.classify
#print axioms Hollow.Marked.classify
