module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenPrice
public import TetraStereo.Combinatorics.UniversalMolClarTwinPauli

@[expose] public section

/-! # Simultaneous lower bounds for unrestricted and restricted settings -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

omit [Fintype I] in
theorem twin (c : Chart E) : Permit E .potential (Physical.setting (Twin.mask c)) :=
  constant_right _ (fun _ _ => rfl)

/-- The same two real, pure, orthogonal singlets work for every setting class. -/
structure PauliHard (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ)
    : Prop extends Hard E n v w where
  total : ∀ {m W}, Permit E m W → variation (seen W v) (seen W w) ≤ rate m ^ n
  hellinger : ∀ {W}, Permit E .potential W →
    rootLoss (seen W v) (seen W w) ≤ 2 * (3/5:ℝ)^n
  event : ∀ {m k x y}, Plan E m v w k x y →
    |x.accept - y.accept| ≤ 1 - (1 - rate m ^ n)^k
  cost : ∀ {m k x y}, Plan E m v w k x y → 2/3 ≤ success x y →
    (rate m)⁻¹ ^ n / 3 ≤ x.copies ∧ (rate m)⁻¹ ^ n / 3 ≤ y.copies ∧
    (rate m)⁻¹ ^ n / 3 ≤ (k:ℝ)
  price : ∀ {k x y}, Plan E .potential v w k x y → 2/3 ≤ success x y → Price n k x y

theorem pauli_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (v : l.Valid E) (pos : 0 < n) : PauliHard E n (l.cat false) (l.cat true) :=
  ⟨hard_layout pos v,fun p => Layout.mode_tv v p,fun p => Layout.mode_root v p,
    fun t => Layout.plan_event v pos t,fun t => Layout.plan_cost v pos t,
    fun t => Layout.price v pos t⟩

theorem pauli_sextets (pos : 0 < n) (h : Sextets E n) : ∃ v w, PauliHard E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,pauli_layout e pos⟩

theorem pauli_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, PauliHard E n v w :=
  pauli_sextets pos h.1

theorem PauliHard.stripes (p : PauliHard E n v w) (c : Chart E) :
    variation (seen (XYZ.setting c) v) (seen (XYZ.setting c) w) ≤ (12 / Real.sqrt 240)^n ∧
    variation (seen (Physical.setting (Twin.mask c)) v)
      (seen (Physical.setting (Twin.mask c)) w) ≤ (12 / Real.sqrt 240)^n :=
  ⟨p.total (stripe c),p.total (twin c)⟩

assert_kernel_only twin
assert_kernel_only pauli_sextets
assert_kernel_only pauli_clar
assert_kernel_only PauliHard.stripes

end
end TetraStereo.Clar.Hidden
