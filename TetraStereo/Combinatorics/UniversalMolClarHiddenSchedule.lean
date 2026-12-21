module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTwin
public import TetraStereo.Combinatorics.UniversalMolClarHiddenStripes

@[expose] public section

/-! # Exact single-setting sample rates of both fixed readouts on one hard pair -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

def twinRate (d : ℕ) : ℝ := (2/3:ℝ)^d

structure Schedule (n : ℕ) (c : Chart E) (v w : Bits I → ℂ) : Prop where
  xyz : Exposure n (stripedRate n) (XYZ.setting c) v w
  affordable : ∀ k : ℕ, (5/3:ℝ)^n ≤ k → Enough (XYZ.setting c) v w k
  paired : ∃ d d' : ℕ, d + d' = n ∧
    Exposure n (twinRate d) (Physical.setting (Twin.mask c)) v w ∧
    Exposure n (twinRate d') (Physical.setting (Twin.mask (Twin.shift c))) v w

structure Witness (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ)
    : Prop extends CalibratedHard E n v w where
  schedules : ∀ c : Chart E, Schedule n c v w

theorem witness_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Witness E n (l.cat false) (l.cat true) := by
  refine ⟨calibrated_layout h pos,fun c => ?_⟩
  have e := Layout.stripe_exposure h pos c
  exact ⟨e,fun _ => stripe_enough c e (l.energy pos false) (l.energy pos true),
    l.doubles c,l.doubles (Twin.shift c),Layout.both_masks h c,Layout.twin_exposure h pos c,
    Layout.twin_exposure h pos (Twin.shift c)⟩

theorem witness (pos : 0 < n) (h : Sextets E n) : ∃ v w, Witness E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,witness_layout e pos⟩

theorem witness_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Witness E n v w :=
  witness pos h.1

assert_kernel_only witness_layout
assert_kernel_only witness
assert_kernel_only witness_clar

end
end TetraStereo.Clar.Hidden
