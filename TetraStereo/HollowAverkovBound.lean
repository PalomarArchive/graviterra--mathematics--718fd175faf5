module

public import TetraStereo.HollowMarkedTransfer
public import TetraStereo.HollowChartExtensions
public import TetraStereo.HollowMove
public import TetraStereo.HollowTerminal

@[expose] public section

/-! The sharp volume inequality for maximal hollow lattice polytopes.
No Fine interior hypothesis, choice of a coordinate flag or result from
outside Lean is assumed. This inequality is separate from the assertion
of uniqueness of the equality example. -/
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {n k d : ℕ}

theorem translated_advance {P : Set (Space (k+d))}
    (p : Simplex.LatticePolytope P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice (k+d)) (interior P))
    (kp : 1 ≤ k) (hd : 2 ≤ d)
    (g : Space (k+d) →ₗ[ℝ] Space k) (onto : g '' Lattice (k+d) = Lattice k)
    (el : Eligible (g '' P) 0)
    (higher : ∀ j, k < j → j < k+d → ∀ u : Space (k+d) →ₗ[ℝ] Space j,
      u '' Lattice (k+d) = Lattice j → (f 1 j:ℝ) < (j.factorial:ℝ)*volume.real (u '' P))
    (big : (f 1 (k+d-1):ℝ)^2 ≤ ((k+d).factorial:ℝ)*volume.real P) :
    HasRank P (k+1) := by
  obtain ⟨e,he,grid,vol⟩ := split_projection g onto
  have hi : e '' interior P = interior (e '' P) :=
    e.toContinuousLinearEquiv.toHomeomorph.image_interior P
  have ff : (interior (e '' P)).Nonempty := by rw [← hi]; exact full.image _
  have hh : Disjoint (Lattice k ×ˢ Lattice d) (interior (e '' P)) := by
    rw [← hi,← grid,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp hol hx (e.injective eq ▸ hy)
  have be : base (e '' P) = g '' P := by simp only [base,image_image,he]
  have bb : volume.real (e '' P) = volume.real P := by rw [measureReal_def,vol]; rfl
  obtain ⟨S,fs,ls,eq⟩ := p
  have lat : ∀ x ∈ e '' S, x.1 ∈ Lattice k ∧ x.2 ∈ Lattice d := by
    rintro _ ⟨x,hx,rfl⟩
    exact show e x ∈ Lattice k ×ˢ Lattice d by rw [← grid]; exact mem_image_of_mem _ (ls hx)
  have ke : e '' P = convexHull ℝ (e '' S) := by rw [← eq]; exact e.toLinearMap.image_convexHull S
  obtain ⟨u,hu,a,ea⟩ := advance (fs.image _) lat ke kp hd ff hh (by rwa [be])
    (chart_extensions e grid higher) (by rwa [bb])
  refine ⟨by omega,by omega,u.comp e.toLinearMap,?_,a,?_⟩
  · change (u ∘ e) '' _ = _
    rw [image_comp,grid,hu]
  change Eligible ((u ∘ e) '' P) a
  rwa [image_comp]

theorem last_rank {P : Set (Space n)} (hn : 2 ≤ n) (p : Simplex.MaximalPoly 1 P)
    (big : (f 1 (n-1):ℝ)^2 ≤ (n.factorial:ℝ)*volume.real P) :
    HasRank P (n-1) := by
  obtain ⟨k,kp,kn,g,onto,a,el,_,top,higher⟩ := marked_reduction hn p big
  by_cases eq : k = n-1
  · rw [← eq]
    exact ⟨kp,kn,g,onto,a,el⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le kn.le
  obtain ⟨z,hz,hg⟩ := show a ∈ g '' Lattice (k+d) by rw [onto]; exact el.1
  apply (top (k+1) (by omega) (move_back hz ?_)).elim
  apply translated_advance (move_poly p.1 hz) _ (move_hollow p hz) kp (by omega) g onto
  · rw [move_image,hg]
    exact el.zero
  · intro j kj jn u hu
    rw [move_image,move_vol]
    exact higher j kj jn u hu
  · rwa [move_vol]
  · rw [move_interior]
    exact p.2.1.image _

theorem finish {P : Set (Space (k+1))} (p : Simplex.MaximalPoly 1 P) (r : HasRank P k) :
    ((k+1).factorial:ℝ)*volume.real P ≤ (f 1 k:ℝ)^2 := by
  obtain ⟨kp,_,g,onto,a,el⟩ := r
  have first := el.first kp (lattice_image p.1 g onto)
  obtain ⟨e,he,grid,vol⟩ := split_projection g onto
  have hi : e '' interior P = interior (e '' P) :=
    e.toContinuousLinearEquiv.toHomeomorph.image_interior P
  have ff : (interior (e '' P)).Nonempty := by rw [← hi]; exact p.2.1.image _
  have hh : Disjoint (Lattice k ×ˢ Lattice 1) (interior (e '' P)) := by
    rw [← hi,← grid,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact (show x ∉ interior P by simpa using p.2.2.1 x hx) (e.injective eq ▸ hy)
  have be : base (e '' P) = g '' P := by simp only [base,image_image,he]
  rw [← be] at el first
  have le := terminal_at (K := e '' P) (p.1.compact.image e.toContinuousLinearEquiv.continuous) (p.1.convex.linear_image e.toLinearMap)
    ff hh el.1 el.2.1 first
  have bb : volume.real (e '' P) = volume.real P := by rw [measureReal_def,vol]; rfl
  rwa [bb] at le

end Hollow.Marked

namespace Hollow
open Diameter Marked

theorem averkov_volume {n : ℕ} {P : Set (Space n)} (hn : 2 ≤ n)
    (p : Simplex.MaximalPoly 1 P) :
    (n.factorial:ℝ)*volume.real P ≤ (f 1 (n-1):ℝ)^2 := by
  rcases lt_or_ge ((n.factorial:ℝ)*volume.real P) ((f 1 (n-1):ℝ)^2) with lt|big
  · exact lt.le
  have hr := last_rank hn p big
  cases n with
  | zero => omega
  | succ k => exact finish p hr

theorem averkov_bound {n : ℕ} {P : Set (Space n)} (hn : 1 ≤ n)
    (p : Simplex.MaximalPoly 1 P) :
    (n.factorial:ℝ)*volume.real P ≤ (f 1 (n-1):ℝ)^2 := by
  rcases hn.eq_or_lt with rfl|lt
  · have hol : Disjoint (Lattice 1) (interior P) :=
      disjoint_left.mpr fun z hz => by simpa using p.2.2.1 z hz
    simpa [f] using (terminal_interval p.1.compact p.1.convex
      (p.2.1.mono interior_subset) hol).1
  exact averkov_volume lt p

/-- The target is attained and is the actual maximum. -/
theorem averkov_maximum (k : ℕ) :
    IsGreatest {v : ℝ | ∃ P : Set (Space (k+1)), Simplex.MaximalPoly 1 P ∧
      v = ((k+1).factorial:ℝ)*volume.real P} ((f 1 k:ℝ)^2) := by
  obtain ⟨h,eq⟩ := Simplex.averkov_example k
  refine ⟨⟨_,h,eq.symm⟩,?_⟩
  rintro _ ⟨P,p,rfl⟩
  exact averkov_bound (by omega) p

end Hollow
assert_kernel_only Hollow.averkov_bound
assert_kernel_only Hollow.averkov_maximum
#print axioms Hollow.averkov_maximum
assert_kernel_only Hollow.Marked.translated_advance
assert_kernel_only Hollow.Marked.last_rank
assert_kernel_only Hollow.Marked.finish
assert_kernel_only Hollow.averkov_volume
#print axioms Hollow.averkov_volume
