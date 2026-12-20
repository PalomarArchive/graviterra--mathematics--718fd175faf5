module

public import TetraStereo.HollowAppended
public import TetraStereo.HollowGapWidth
public import TetraStereo.HollowMaximalMark

@[expose] public section

/-! A marked quotient of rank at least two. If the total mass is
large and no higher-rank image is small, a primitive interval in the
central section has at most one interior integer. All volume inputs
refer to actual bodies, and no numerical flag is supplied. -/
open Set MeasureTheory
namespace Hollow.Marked
open Diameter HighCheck
variable {k d G : ℕ} {K : Set (Space k × Space d)}

/-- Proper images retaining the base coordinates. -/
def LargeExtensions (K : Set (Space k × Space d)) (G : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < d → ∀ u : Space d →ₗ[ℝ] Space i, u '' Lattice d = Lattice i →
    (f G i : ℝ) < ((k+i).factorial:ℝ)*volume.real (appendImage K u)

theorem section_narrow (kp : 2 ≤ k) (hd : 2 ≤ d)
    (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice d) (interior (fibre K 0)))
    (p : Simplex.LatticePolytope (base K)) (ha : (0:Space k) ∈ interior (base K))
    (gg : 6 ≤ G) (mark : First (base K) 0 G) (higher : LargeExtensions K G)
    (big : (f G (d-1):ℝ)^2 ≤ ((k+d).factorial:ℝ)*volume.real K) :
    ¬ WidthAt (fibre K 0) (1+2/max (G:ℝ) ((k.factorial:ℝ)*volume.real (base K))) := by
  intro width
  obtain ⟨i,ip,lt,u,hu,v⟩ := appended_restart hk cv full kp hd p ha mark gg hol width big
  have le := (higher i (by omega) lt u hu).trans v
  have id : f G i = f G (i-1)*(f G (i-1)+1) := by
    exact (congrArg (f G) (show i=i-1+1 by omega)).trans (f.eq_2 _ _)
  rw [id] at le
  push_cast at le
  nlinarith [Nat.cast_nonneg (α := ℝ) (f G (i-1))]

theorem long_interval (hd : 2 ≤ d) (kp : 0 < k)
    (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (p : Simplex.LatticePolytope (base K)) (ha : (0:Space k) ∈ interior (base K))
    (gp : (0:ℝ) < G) (mark : First (base K) 0 G) (higher : LargeExtensions K G)
    (l : Space d →ₗ[ℝ] ℝ) (hl : l '' Lattice d = range Int.cast) :
    1+1/(G:ℝ) < volume.real (l '' fibre K 0) := by
  have onto := singleton_primitive l hl
  have le := appended hk cv full kp p ha mark gp.le zero_lt_one _ onto
  have lo := higher 1 le_rfl hd _ onto
  rw [singleton_volume] at le
  norm_num [f] at le lo
  by_contra! short
  have upper := mul_le_mul_of_nonneg_right short (sq_nonneg (G:ℝ))
  rw [show (1+1/(G:ℝ))*(G:ℝ)^2 = (G:ℝ)*(G+1) by field_simp] at upper
  linarith only [le,lo,upper]

/-- After a maximal-rank choice, a nonterminal quotient of rank at least
two leaves a single primitive interval with a strict lower endpoint gap. -/
theorem forced_interval {S : Set (Space k × Space d)} (fs : S.Finite)
    (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ p.2 ∈ Lattice d)
    (ke : K = convexHull ℝ S) (kp : 2 ≤ k) (hd : 2 ≤ d)
    (full : (interior K).Nonempty) (hol : Disjoint (Lattice k ×ˢ Lattice d) (interior K))
    (ha : (0:Space k) ∈ interior (base K)) (gg : 6 ≤ G)
    (mark : First (base K) 0 G) (higher : LargeExtensions K G)
    (big : (f G (d-1):ℝ)^2 ≤ ((k+d).factorial:ℝ)*volume.real K) :
    ∃ l : Space d →ₗ[ℝ] ℝ, l '' Lattice d = range Int.cast ∧
      ∃ (z : ℤ) (p q : ℝ), 1/(G:ℝ) < p ∧ p ≤ q ∧ q ≤ 1 ∧
        l '' fibre K 0 = Icc ((z:ℝ)-p) ((z:ℝ)+q) := by
  have hk : IsCompact K := by rw [ke]; exact fs.isCompact_convexHull ℝ
  have cv : Convex ℝ K := by rw [ke]; exact convex_convexHull ℝ _
  have h : Disjoint (Lattice d) (interior (fibre K 0)) := by
    rw [fibre_interior cv full ha,disjoint_left]
    exact fun x hx hx' => disjoint_left.mp hol (show ((0:Space k),x) ∈ Lattice k ×ˢ Lattice d
      from ⟨⟨0,by ext; simp⟩,hx⟩) hx'
  have p : Simplex.LatticePolytope (base K) := by
    refine ⟨Prod.fst '' S,fs.image _,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (lat x hx).1
    unfold base
    rw [ke]
    exact ((LinearMap.fst ℝ (Space k) (Space d)).image_convexHull S).symm
  have nw := section_narrow kp hd hk cv full h p ha gg mark higher big
  have wp := mul_pos (show (0:ℝ) < k.factorial by positivity)
    (volume_positive p.compact ⟨_,ha⟩)
  have gp : (0:ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  obtain ⟨l,hl,or⟩ := narrow_interval fs lat ke ha wp (le_max_right _ _) nw gp
  exact ⟨l,hl,or.resolve_left (long_interval hd (by omega) hk cv full p ha gp mark higher l hl).not_ge⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.section_narrow
assert_kernel_only Hollow.Marked.long_interval
assert_kernel_only Hollow.Marked.forced_interval
#print axioms Hollow.Marked.forced_interval
