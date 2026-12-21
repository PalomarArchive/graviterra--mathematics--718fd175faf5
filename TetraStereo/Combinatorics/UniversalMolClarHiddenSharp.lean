module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBands
public import TetraStereo.Combinatorics.UniversalMolClarHiddenConstants

@[expose] public section

/-! # Sharp rates up to fixed factors for arbitrary Pauli masks -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)} {r : Bool}

/-- All three Pauli classes on one and the same pair of matching singlets. -/
structure Sharp (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ)
    : Prop extends Optimal E n v w where
  best : ∀ r W, Permit E (paletteMode r) W →
    rootLoss (seen W v) (seen W w) ≤ 2 * branchMass r n
  witness : ∀ r, ∃ W, Permit E (paletteMode r) W ∧
    2 * (capture r * branchMass r n) ≤ rootLoss (seen W v) (seen W w)

theorem sharp_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Sharp E n (l.cat false) (l.cat true) :=
  ⟨optimal_layout h pos,fun _ _ p => l.permitted p,
    fun r => ⟨l.paired r,l.paired_permit E r,l.paired_loss r⟩⟩

theorem sharp (pos : 0 < n) (h : Sextets E n) : ∃ v w, Sharp E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,sharp_layout e pos⟩

theorem sharp_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Sharp E n v w :=
  sharp pos h.1

theorem solid_sharp (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Sharp (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    sharp_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

theorem Sharp.binary_exact (e : Sharp E n v w) :
    ∃ W, Permit E .binary W ∧ 1 - affinity (seen W v) (seen W w) = branchMass true n := by
  obtain ⟨W,p,h⟩ := e.witness true
  have d := e.best true W p
  refine ⟨W,p,?_⟩
  have f := rootLoss_eq (seen_dist p.basis e.first.2.2.1) (seen_dist p.basis e.second.2.2.1)
  simp only [capture,ite_true,one_mul] at h
  linarith only [d,h,f]

theorem Sharp.suffices (e : Sharp E n v w) (r : Bool) :
    ∃ W, Permit E (paletteMode r) W ∧
      ∀ k : ℕ, 1/2 ≤ k * (capture r * branchMass r n) → Enough W v w k := by
  obtain ⟨W,p,h⟩ := e.witness r
  refine ⟨W,p,fun k t => ?_⟩
  have hv := e.first.2.2.1
  have hw := e.second.2.2.1
  apply enough p.basis hv hw
  rw [rootLoss_eq (seen_dist p.basis hv) (seen_dist p.basis hw)] at h
  exact t.trans (mul_le_mul_of_nonneg_left (by linarith only [h]) (Nat.cast_nonneg k))

assert_kernel_only sharp
assert_kernel_only sharp_clar
assert_kernel_only solid_sharp
assert_kernel_only Sharp.binary_exact
assert_kernel_only Sharp.suffices

end
end TetraStereo.Clar.Hidden
