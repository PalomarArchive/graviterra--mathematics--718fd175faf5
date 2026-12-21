module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCyclicTests
public import TetraStereo.Combinatorics.UniversalMolClarHiddenAsymptotic

@[expose] public section

/-! # One pair displays both the Pauli frontier and the all-axis obstruction -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- A single pair with all the testing and schedule conclusions. -/
structure Laboratory (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) :
    Prop extends Frontier E n v w where
  axes : ∀ W, Product.Basis W → variation (seen W v) (seen W w) ≤ (49/50:ℝ)^n
  local_effects : ∀ {Z : Type} [Fintype Z] (M : Sites I → Z → Quantum.Obs Bool),
    (∀ i, POVM (M i)) → variation (record M v) (record M w) ≤ (59/60:ℝ)^n
  cyclic_protocol : ∀ {b k x y}, Test b v w k x y → Budget (Cyclic.limit b ^ n) k x y

theorem laboratory_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Laboratory E n (l.cat false) (l.cat true) :=
  ⟨frontier_layout h pos,fun _ p => l.basis_cyclic p,fun _ p => l.povm_cyclic p,
    fun t => l.cyclic_protocol pos t⟩

theorem laboratory (pos : 0 < n) (h : Sextets E n) : ∃ v w, Laboratory E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,laboratory_layout e pos⟩

theorem laboratory_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Laboratory E n v w :=
  laboratory pos h.1

theorem Laboratory.advantage_bound (h : Laboratory E n v w) {b : Bool}
    (t : Test b v w k x y) :
    |x.accept - y.accept| ≤ 1 - (1-Cyclic.limit b^n)^k := by
  have a := (h.cyclic_protocol t).exact_cost
  have u := (h.cyclic_protocol (t.complement h.first.2.2.1 h.second.2.2.1)).exact_cost
  simp only [Result.flip] at u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Laboratory.copies_bound (h : Laboratory E n v w) {b : Bool}
    (t : Test b v w k x y) (s : 2/3 ≤ success x y) :
    (Cyclic.limit b)⁻¹ ^ n / 3 ≤ x.copies ∧ (Cyclic.limit b)⁻¹ ^ n / 3 ≤ y.copies ∧
    (Cyclic.limit b)⁻¹ ^ n / 3 ≤ (k:ℝ) := by
  have d := pow_pos (Cyclic.limit_pos b) n
  unfold success at s
  have step (z : ℝ) (u : 1 - Cyclic.limit b ^ n * z ≤ 1 - x.accept + y.accept) :
      (Cyclic.limit b)⁻¹ ^ n / 3 ≤ z := by
    rw [inv_pow,←one_div,div_right_comm]
    apply (div_le_iff₀ d).mpr
    linarith
  have p := h.cyclic_protocol t
  have a := step _ p.expected_left
  exact ⟨a,step _ p.expected_right,a.trans p.left.budget⟩

theorem Laboratory.axes_cost (h : Laboratory E n v w)
    (t : Test true v w k x y) (s : 2/3 ≤ success x y) :
    (50/49:ℝ)^n / 3 ≤ x.copies ∧ (50/49:ℝ)^n / 3 ≤ y.copies ∧
    (50/49:ℝ)^n / 3 ≤ (k:ℝ) := by
  rw [show (50/49:ℝ) = (Cyclic.limit true)⁻¹ by norm_num [Cyclic.limit]]
  exact h.copies_bound t s

theorem Laboratory.effects_cost (h : Laboratory E n v w)
    (t : Test false v w k x y) (s : 2/3 ≤ success x y) :
    (60/59:ℝ)^n / 3 ≤ x.copies ∧ (60/59:ℝ)^n / 3 ≤ y.copies ∧
    (60/59:ℝ)^n / 3 ≤ (k:ℝ) := by
  rw [show (60/59:ℝ) = (Cyclic.limit false)⁻¹ by norm_num [Cyclic.limit]]
  exact h.copies_bound t s

theorem solid_laboratory (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Laboratory (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    laboratory_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only laboratory
assert_kernel_only laboratory_clar
assert_kernel_only Laboratory.advantage_bound
assert_kernel_only Laboratory.axes_cost
assert_kernel_only Laboratory.effects_cost
assert_kernel_only solid_laboratory

end
end TetraStereo.Clar.Hidden
