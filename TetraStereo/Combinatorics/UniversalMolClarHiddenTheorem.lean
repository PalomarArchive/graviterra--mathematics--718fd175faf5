module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenRisk
public import TetraStereo.Combinatorics.UniversalMolClarHiddenArrange
public import TetraStereo.Combinatorics.UniversalMolClarLaw

@[expose] public section

/-! # Exponential local sample cost on every graph with simultaneous sextets -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {n : ℕ}

def Target (E : I → I → Prop) (v : Bits I → ℂ) : Prop :=
  Support.Drawn E (vector v) ∧ Support.Invariant v ∧
    energy (vector v) = 1 ∧ ∀ z, conj (v z) = v z

/-- One particular pair resists all preselected local measurements.
A test may still adapt to every outcome of all previous copies. -/
structure Hard (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) : Prop where
  first : Target E v
  second : Target E w
  orthogonal : form v w eye = 0
  bases : ∀ W, Product.Basis W →
    variation (seen W v) (seen W w) ≤ (1 - 8/2475:ℝ)^n
  effects : ∀ {Z : Type} [Fintype Z] (M : Sites I → Z → Obs Bool),
    (∀ i, POVM (M i)) → variation (record M v) (record M w) ≤ (419/420:ℝ)^n
  adaptive : ∀ {b k x y}, Test b v w k x y →
    |x.accept - y.accept| ≤ 1 - (1 - base b ^ n)^k
  lower : ∀ {b k x y}, Test b v w k x y → 2/3 ≤ success x y →
    (base b)⁻¹ ^ n / 3 ≤ x.copies ∧ (base b)⁻¹ ^ n / 3 ≤ y.copies ∧
    (base b)⁻¹ ^ n / 3 ≤ (k:ℝ)

theorem hard_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (pos : 0 < n) (valid : l.Valid E) : Hard E n (l.cat false) (l.cat true) := by
  have good (b : Bool) : Target E (l.cat b) :=
    ⟨Layout.drawn valid b,Support.member_invariant (Layout.cat_mem valid b),
      l.energy pos b,l.cat_real b⟩
  refine ⟨good false,good true,?_,fun _ t => l.projective t,fun _ h => l.povm h,
    fun t => event_bound l pos t,fun t => (test_le l pos t).expected_cost⟩
  rw [form_eye,l.orthonormal pos]
  rfl

theorem sextets (pos : 0 < n) (h : Sextets E n) :
    ∃ v w, Hard E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,hard_layout pos e⟩

theorem clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Hard E n v w :=
  sextets pos h.1

theorem Hard.projective_cost {v w : Bits I → ℂ} (h : Hard E n v w)
    {k x y} (t : Test true v w k x y) (s : 2/3 ≤ success x y) :
    (2475/2467:ℝ)^n / 3 ≤ x.copies ∧ (2475/2467:ℝ)^n / 3 ≤ y.copies ∧
    (2475/2467:ℝ)^n / 3 ≤ (k:ℝ) := by
  rw [show (2475/2467:ℝ) = (base true)⁻¹ by norm_num [base]]
  exact h.lower t s

theorem Hard.povm_cost {v w : Bits I → ℂ} (h : Hard E n v w)
    {k x y} (t : Test false v w k x y) (s : 2/3 ≤ success x y) :
    (420/419:ℝ)^n / 3 ≤ x.copies ∧ (420/419:ℝ)^n / 3 ≤ y.copies ∧
    (420/419:ℝ)^n / 3 ≤ (k:ℝ) := by
  rw [show (420/419:ℝ) = (base false)⁻¹ by norm_num [base]]
  exact h.lower t s

assert_kernel_only hard_layout
assert_kernel_only sextets
assert_kernel_only clar
assert_kernel_only Hard.projective_cost
assert_kernel_only Hard.povm_cost

end
end TetraStereo.Clar.Hidden
