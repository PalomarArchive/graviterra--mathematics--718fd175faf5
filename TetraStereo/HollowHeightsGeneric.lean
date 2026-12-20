module

public import TetraStereo.HollowDiameterGrid
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section

/-!
# Generic heights for a finite point configuration

Choose one nontrivial affine relation on each dependent subset. Each such
relation cuts out a proper hyperplane of heights. Avoiding these finitely
many hyperplanes forces every contact set with an affine map to be
affinely independent, including the contact sets on the lower hull.
-/
namespace Hollow.Diameter
variable {d : ℕ}

/-- A single height assignment detects a relation on every dependent subset. -/
theorem generic_heights_finset (S : Finset (Space d)) :
    ∃ h : Space d → ℝ, ∀ T : Finset (Space d), T ⊆ S →
      ¬ AffineIndependent ℝ (fun i : T => (i : Space d)) →
      ∃ c : Space d → ℝ, ∑ x ∈ T, c x = 0 ∧ ∑ x ∈ T, c x • x = 0 ∧
        ∑ x ∈ T, c x * h x ≠ 0 := by
  classical
  let D := S.powerset.filter fun T : Finset (Space d) =>
    ¬ AffineIndependent ℝ (fun i : T => (i : Space d))
  have relation (T : D) : ∃ c : Space d → ℝ, ∑ x ∈ T.val, c x • x = 0 ∧
      ∑ x ∈ T.val, c x = 0 ∧ ∃ x ∈ T.val, c x ≠ 0 :=
    exists_nontrivial_relation_sum_zero_of_not_affine_ind (Finset.mem_filter.mp T.property).2
  choose c balance total nontrivial using relation
  let F (T : D) : Module.Dual ℝ (Space d → ℝ) :=
    ∑ x ∈ T.val, c T x • (LinearMap.proj x : (Space d → ℝ) →ₗ[ℝ] ℝ)
  have eval (T : D) (h : Space d → ℝ) : F T h = ∑ x ∈ T.val, c T x * h x := by
    simp [F,LinearMap.sum_apply]
  have proper (T : D) : ∃ h, F T h ≠ 0 := by
    obtain ⟨x,hx,nz⟩ := nontrivial T
    refine ⟨fun y => if y = x then 1 else 0,?_⟩
    rw [eval,Finset.sum_eq_single_of_mem x hx]
    · simpa using nz
    · intro y _ ne
      simp [ne]
  obtain ⟨h,avoid⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists F proper
  refine ⟨h,fun T sub dep => ?_⟩
  let i : D := ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,dep⟩⟩
  refine ⟨c i,total i,balance i,?_⟩
  rw [← show F i h = ∑ x ∈ T, c i x * h x from eval i h]
  exact avoid i

/-- Any affine map annihilates every relation with zero total weight. -/
theorem relation_affine {T : Finset (Space d)} {c : Space d → ℝ}
    (total : ∑ x ∈ T, c x = 0) (balance : ∑ x ∈ T, c x • x = 0)
    (f : Space d →ᵃ[ℝ] ℝ) : ∑ x ∈ T, c x * f x = 0 := by
  have decomp (x : Space d) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add,add_zero] using f.map_vadd 0 x
  calc
    ∑ x ∈ T, c x * f x = ∑ x ∈ T, (f.linear (c x • x) + c x * f 0) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [decomp x,mul_add,map_smul,smul_eq_mul]
    _ = f.linear (∑ x ∈ T, c x • x) + (∑ x ∈ T, c x) * f 0 := by
      rw [Finset.sum_add_distrib,map_sum,Finset.sum_mul]
    _ = 0 := by rw [balance,total,map_zero,zero_mul,add_zero]

/-- No dependent subset of a finite set can interpolate these heights affinely. -/
theorem generic_heights {S : Set (Space d)} (hs : S.Finite) :
    ∃ h : Space d → ℝ, ∀ T : Set (Space d), T ⊆ S →
      ¬ AffineIndependent ℝ (fun i : T => (i : Space d)) →
      ¬ ∃ f : Space d →ᵃ[ℝ] ℝ, ∀ x ∈ T, h x = f x := by
  obtain ⟨h,good⟩ := generic_heights_finset hs.toFinset
  refine ⟨h,fun T sub dep => ?_⟩
  rintro ⟨f,hf⟩
  have ht := hs.subset sub
  have inc : ht.toFinset ⊆ hs.toFinset := fun _ hx =>
    hs.mem_toFinset.mpr (sub (ht.mem_toFinset.mp hx))
  rw [← ht.coe_toFinset] at dep
  obtain ⟨c,total,balance,detect⟩ := good ht.toFinset inc dep
  apply detect
  refine Eq.trans (Finset.sum_congr rfl ?_) (relation_affine total balance f)
  exact fun x hx => congrArg (c x * ·) (hf x (ht.mem_toFinset.mp hx))

/-- In particular, every affine contact set is independent. -/
theorem generic_contacts {S : Set (Space d)} (hs : S.Finite) :
    ∃ h : Space d → ℝ, ∀ f : Space d →ᵃ[ℝ] ℝ,
      AffineIndependent ℝ (fun i : {x ∈ S | h x = f x} => (i : Space d)) := by
  obtain ⟨h,good⟩ := generic_heights hs
  refine ⟨h,fun f => ?_⟩
  by_contra dep
  exact good {x ∈ S | h x = f x} (fun _ hx => hx.1) dep ⟨f,fun _ hx => hx.2⟩

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.generic_heights_finset
assert_kernel_only Hollow.Diameter.relation_affine
assert_kernel_only Hollow.Diameter.generic_heights
assert_kernel_only Hollow.Diameter.generic_contacts
#print axioms Hollow.Diameter.generic_heights_finset
#print axioms Hollow.Diameter.relation_affine
#print axioms Hollow.Diameter.generic_heights
#print axioms Hollow.Diameter.generic_contacts
