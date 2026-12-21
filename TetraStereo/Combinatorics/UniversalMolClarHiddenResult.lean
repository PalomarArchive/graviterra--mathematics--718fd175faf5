module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenUniform
public import TetraStereo.Combinatorics.UniversalMolClarHiddenFamily

@[expose] public section

/-! # Exponential testing cost on every positive Clar packing, with matching fixed-basis rates -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- A single pair with all the testing and schedule conclusions. -/
structure Obstruction (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) :
    Prop extends Witness E n v w where
  spin : ∀ W, Product.Basis W → variation (seen W v) (seen W w) ≤ (114/115:ℝ)^n
  localPOVM : ∀ {Z : Type} [Fintype Z] (M : Sites I → Z → Quantum.Obs Bool),
    (∀ i, POVM (M i)) → variation (record M v) (record M w) ≤ (139/140:ℝ)^n
  protocol : ∀ {b k x y}, Test b v w k x y → Budget (improved b ^ n) k x y

theorem obstruction_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Obstruction E n (l.cat false) (l.cat true) :=
  ⟨witness_layout h pos,fun _ p => l.basis_loss p,fun _ p => l.povm_loss p,fun t => l.protocol pos t⟩

theorem obstruction (pos : 0 < n) (h : Sextets E n) : ∃ v w, Obstruction E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,obstruction_layout e pos⟩

theorem obstruction_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Obstruction E n v w :=
  obstruction pos h.1

theorem Obstruction.advantage (h : Obstruction E n v w) {b : Bool}
    (t : Test b v w k x y) :
    |x.accept - y.accept| ≤ 1 - (1-improved b^n)^k := by
  have a := (h.protocol t).exact_cost
  have u := (h.protocol (t.complement h.first.2.2.1 h.second.2.2.1)).exact_cost
  simp only [Result.flip] at u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Obstruction.sample (h : Obstruction E n v w) {b : Bool}
    (t : Test b v w k x y) (s : 2/3 ≤ success x y) :
    (improved b)⁻¹ ^ n / 3 ≤ x.copies ∧ (improved b)⁻¹ ^ n / 3 ≤ y.copies ∧
    (improved b)⁻¹ ^ n / 3 ≤ (k:ℝ) := by
  have d := pow_pos (improved_pos b) n
  unfold success at s
  have step (z : ℝ) (u : 1 - improved b ^ n * z ≤ 1 - x.accept + y.accept) :
      (improved b)⁻¹ ^ n / 3 ≤ z := by
    rw [inv_pow,←one_div,div_right_comm]
    apply (div_le_iff₀ d).mpr
    linarith
  have p := h.protocol t
  have a := step _ p.expected_left
  exact ⟨a,step _ p.expected_right,a.trans p.left.budget⟩

theorem Obstruction.spin_cost (h : Obstruction E n v w)
    (t : Test true v w k x y) (s : 2/3 ≤ success x y) :
    (115/114:ℝ)^n / 3 ≤ x.copies ∧ (115/114:ℝ)^n / 3 ≤ y.copies ∧
    (115/114:ℝ)^n / 3 ≤ (k:ℝ) := by
  rw [show (115/114:ℝ) = (improved true)⁻¹ by norm_num [improved]]
  exact h.sample t s

theorem Obstruction.effect_cost (h : Obstruction E n v w)
    (t : Test false v w k x y) (s : 2/3 ≤ success x y) :
    (140/139:ℝ)^n / 3 ≤ x.copies ∧ (140/139:ℝ)^n / 3 ≤ y.copies ∧
    (140/139:ℝ)^n / 3 ≤ (k:ℝ) := by
  rw [show (140/139:ℝ) = (improved false)⁻¹ by norm_num [improved]]
  exact h.sample t s

theorem solid_obstruction (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Obstruction (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    obstruction_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only obstruction
assert_kernel_only obstruction_clar
assert_kernel_only Obstruction.advantage
assert_kernel_only Obstruction.spin_cost
assert_kernel_only Obstruction.effect_cost
assert_kernel_only solid_obstruction

end
end TetraStereo.Clar.Hidden
