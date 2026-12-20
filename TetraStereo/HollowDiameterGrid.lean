module

public import TetraStereo.HollowDiameterFinite
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Injective lattice reduction and a sumset bound at prime mesh sizes. -/
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Hollow.Diameter

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Lattice (d : ℕ) : Set (Space d) := range fun z : Fin d → ℤ => fun i => (z i : ℝ)
variable {d p j : ℕ} {K : Set (Space d)}

/-- The integer lattice does not identify two different members. -/
def Separated (K : Set (Space d)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x - y ∈ Lattice d → x = y

def grid (p : ℕ) [NeZero p] (K : Set (Space d)) (j : ℕ) :
    Finset (Fin d → ZMod p) := by
  classical
  exact Finset.univ.filter fun u => ∃ x ∈ K, ∃ z : Fin d → ℤ,
    (∀ i, (p:ℝ) * ((j:ℝ)*x i) = z i) ∧ (fun i => (z i : ZMod p)) = u

section
variable [NeZero p]
theorem mem_grid {u : Fin d → ZMod p} :
    u ∈ grid p K j ↔ ∃ x ∈ K, ∃ z : Fin d → ℤ,
    (∀ i, (p:ℝ) * ((j:ℝ)*x i) = z i) ∧ (fun i => (z i : ZMod p)) = u := by
  classical
  simp only [grid,Finset.mem_filter,Finset.mem_univ,true_and]

theorem integral {x : Space d} {z : Fin d → ℤ}
    (eq : ∀ i, (p:ℝ) * x i = z i) (zero : ∀ i, (z i : ZMod p) = 0) :
    x ∈ Lattice d := by
  have dv (i : Fin d) := (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) p).mp (zero i)
  choose y hy using dv
  refine ⟨y,?_⟩
  ext i
  apply mul_left_cancel₀ (show (p:ℝ) ≠ 0 by exact_mod_cast NeZero.ne p)
  simp only [eq,hy,Int.cast_mul,Int.cast_natCast]

theorem grid_add (cv : Convex ℝ K) (hj : 0 < j) {a b : Fin d → ZMod p}
    (ha : a ∈ grid p K j) (hb : b ∈ grid p K 1) : a + b ∈ grid p K (j+1) := by
  obtain ⟨x,hx,z,eq,rfl⟩ := mem_grid.mp ha
  obtain ⟨y,hy,w,ey,rfl⟩ := mem_grid.mp hb
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have sum : (j:ℝ)/(j+1)+1/(j+1) = 1 := by rw [← add_div,div_self (by positivity)]
  refine mem_grid.mpr ⟨_,cv hx hy (by positivity) (by positivity) sum,z+w,?_,?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,Int.cast_add,← eq,← ey,
      Nat.cast_add,Nat.cast_one]
    field_simp
  · ext i
    simp

theorem zero_miss (h : ∀ x ∈ K, (j:ℝ) • x ∉ Lattice d) : (0 : Fin d → ZMod p) ∉ grid p K j := by
  intro hm
  obtain ⟨x,hx,z,eq,red⟩ := mem_grid.mp hm
  exact h x hx (integral (p := p) eq (fun i => congrFun red i))

end

theorem finite_estimate [Fact p.Prime] (cv : Convex ℝ K) (hj : 0 < j)
    (h : ∀ x ∈ K, (j:ℝ) • x ∉ Lattice d) :
    j * ((p-1)*(grid p K 1).card) ≤ p^d * (p+j) := by
  apply average
  intro v
  let S := fun i => line (grid p K i) v
  have add (i : ℕ) (hi : 0 < i) (a : ZMod p) (ha : a ∈ S i) (b : ZMod p)
      (hb : b ∈ S 1) : a+b ∈ S (i+1) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [add_smul]
    exact grid_add cv hi (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have miss : (0 : ZMod p) ∉ S j := by
    intro hm
    exact zero_miss (p := p) h (by simpa using (Finset.mem_filter.mp hm).2)
  apply (repeated S add j hj ⟨0,miss⟩).trans
  have key : (S j).card ≤ p := by simpa [ZMod.card] using (S j).card_le_univ
  omega

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.grid_add
assert_kernel_only Hollow.Diameter.finite_estimate
#print axioms Hollow.Diameter.finite_estimate
