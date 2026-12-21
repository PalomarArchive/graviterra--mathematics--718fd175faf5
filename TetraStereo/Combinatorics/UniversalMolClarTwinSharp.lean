module

public import TetraStereo.Combinatorics.UniversalMolClarTwinCriterion
public import TetraStereo.Combinatorics.UniversalMolClarTorusBasis

@[expose] public section

/-! # The two-axis bound is sharp even on real pure states -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum Support Inertia
open scoped Classical ComplexConjugate
noncomputable section
theorem drawn_circle (u : ℂ) : Drawn Patch50.G.edge (Circle.ensemble u) := by
  rw [drawn_iff,Circle.ensemble,inSpan_vector]
  have eq : Circle.psi u = Circle.normalize • (Bonds.bond Torus.root.val +
      u • (Bonds.bond Torus.plus.val - Bonds.bond Torus.minus.val)) := rfl
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Torus.bond_mem Torus.root.property)
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Torus.bond_mem Torus.plus.property)
      (Torus.bond_mem Torus.minus.property))))

theorem real_circle {u : ℂ} (h : conj u = u) : RealRay (Circle.psi u) := by
  refine ⟨1,by simp,fun x => ?_⟩
  simp only [one_mul,Circle.psi,Circle.unscaled,map_mul,map_add,map_sub,
    Circle.normalize_real,Torus.draw_real,h]

theorem distinct {u v : ℂ} (ne : u ≠ v) :
    gram (Circle.ensemble u) ≠ gram (Circle.ensemble v) := by
  intro eq
  obtain ⟨z,nz⟩ : ∃ z, Circle.psi u z ≠ 0 := by
    by_contra! h
    exact ne (Circle.spins_distinct _ _ 0 fun z => by rw [h,zero_mul])
  apply ne
  apply Circle.spins_distinct u v (conj (Circle.psi v z) / conj (Circle.psi u z))
  intro x
  have h : conj (Circle.psi u z) * Circle.psi u x =
      conj (Circle.psi v z) * Circle.psi v x := by
    simpa only [Circle.ensemble,Quantum.vector,gram,Fintype.sum_unique] using
      congrFun (congrFun eq z) x
  rw [div_mul_eq_mul_div,eq_div_iff (by simp [nz]),mul_comm,h]

theorem common_fails :
    Drawn Patch50.G.edge (Circle.ensemble 1) ∧ Drawn Patch50.G.edge (Circle.ensemble (-1)) ∧
    energy (Circle.ensemble 1) = 1 ∧ energy (Circle.ensemble (-1)) = 1 ∧
    RealRay (Circle.psi 1) ∧ RealRay (Circle.psi (-1)) ∧
    AllCommon (Circle.ensemble 1) (Circle.ensemble (-1)) ∧
    ¬SameReal (Circle.ensemble 1) (Circle.ensemble (-1)) := by
  have a := drawn_circle 1
  have b := drawn_circle (-1)
  refine ⟨a,b,(Circle.normalization _ (by simp)).2,(Circle.normalization _ (by simp)).2,
    real_circle (by simp),real_circle (by simp),?_,?_⟩
  · exact (same_axis a b).mpr fun z => (Circle.same_z (-1) (by simp) z).symm
  exact fun h => distinct (u := 1) (v := -1) (by norm_num)
    (real_ray (f := Circle.psi 1) (real_circle (by simp)) h)

theorem two_necessary : ¬CommonSuffices Patch50.G.edge := by
  obtain ⟨a,b,m,n,_,_,obs,fail⟩ := common_fails
  intro enough
  apply fail
  apply enough a b _ _ obs
  · rw [read_energy,m,Complex.ofReal_one]
  rw [read_energy,n,Complex.ofReal_one]

theorem pauli_separates :
    ∃ z, Quantum.read (Circle.ensemble 1) (effect (Physical.setting (mask Patch50.chart) z)) ≠
      Quantum.read (Circle.ensemble (-1)) (effect (Physical.setting (mask Patch50.chart) z)) := by
  obtain ⟨a,b,_,_,_,_,_,fail⟩ := common_fails
  by_contra! bad
  exact fail ((tables Patch50.chart a b).mp (Physical.all_marginals.mp
    ((one_setting Patch50.chart a b).mp bad)))

assert_kernel_only drawn_circle
assert_kernel_only common_fails
assert_kernel_only two_necessary
assert_kernel_only pauli_separates
end
end TetraStereo.Clar.Twin
