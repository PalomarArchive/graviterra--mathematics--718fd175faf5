module

public import TetraStereo.HollowAverkovReduction
public import TetraStereo.HollowUniversal

@[expose] public section

/-! Choosing a largest admissible rank avoids assuming an infimum
over all projections is attained. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter Simplex
variable {k d : ℕ} {Q : Set (Space k)} {P : Set (Space d)}

def Eligible (Q : Set (Space k)) (a : Space k) : Prop :=
  a ∈ Lattice k ∧ a ∈ interior Q ∧
   ((k.factorial:ℝ)*volume.real Q ≤ (f 1 k:ℝ) ∨
     ∀ h : Space k →ᵃ[ℝ] ℝ, h a = 1 → (∀ y ∈ Q, 0 ≤ h y) →
       ((k+1).factorial:ℝ) * (∫ y in Q, h y) < (f 1 k:ℝ)^2)

theorem Eligible.first {a : Space k} (e : Eligible Q a)
    (kp : 0 < k) (p : LatticePolytope Q) : First Q a (f 1 k) := by
  rcases e.2.2 with sm | m
  · exact first_of_small kp p e.1 e.2.1 sm
  exact fun h eh nn => (m h eh nn).le

def HasRank (P : Set (Space d)) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < d ∧ ∃ g : Space d →ₗ[ℝ] Space k, g '' Lattice d = Lattice k ∧
    ∃ a, Eligible (g '' P) a

theorem maximal_rank (hd : 2 ≤ d) (p : MaximalPoly 1 P)
    (big : (f 1 (d-1):ℝ)^2 ≤ (d.factorial:ℝ)*volume.real P) :
    ∃ k, HasRank P k ∧ ∀ j, k < j → ¬ HasRank P j := by
  classical
  obtain ⟨k,hk,lt,g,onto,_,le,z,hz,hi⟩ := averkov_reduction hd p big
  have hr : HasRank P k := ⟨hk,lt,g,onto,z,hz,hi,Or.inl le⟩
  refine ⟨Nat.findGreatest (HasRank P) d,Nat.findGreatest_spec lt.le hr,?_⟩
  intro j up hj
  exact up.not_ge (Nat.le_findGreatest hj.2.1.le hj)

theorem marked_reduction (hd : 2 ≤ d) (p : MaximalPoly 1 P)
    (big : (f 1 (d-1):ℝ)^2 ≤ (d.factorial:ℝ)*volume.real P) :
    ∃ k, 1 ≤ k ∧ k < d ∧ ∃ g : Space d →ₗ[ℝ] Space k, g '' Lattice d = Lattice k ∧
      ∃ a, Eligible (g '' P) a ∧ First (g '' P) a (f 1 k) ∧
       (∀ j, k < j → ¬ HasRank P j) ∧
       ∀ j, k < j → j < d → ∀ u : Space d →ₗ[ℝ] Space j, u '' Lattice d = Lattice j →
        (f 1 j:ℝ) < (j.factorial:ℝ)*volume.real (u '' P) := by
  obtain ⟨k,⟨kp,lt,g,hg,a,e⟩,max⟩ := maximal_rank hd p big
  refine ⟨k,kp,lt,g,hg,a,e,e.first kp (lattice_image p.1 g hg),max,?_⟩
  intro j lj jd u hu
  by_contra! small
  obtain ⟨z,hz,hi⟩ := p.projection u hu jd
  exact max j lj ⟨by omega,jd,u,hu,z,hz,by simpa using hi,Or.inl small⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.Eligible.first
assert_kernel_only Hollow.Marked.maximal_rank
assert_kernel_only Hollow.Marked.marked_reduction
#print axioms Hollow.Marked.marked_reduction
