module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBinary
public import TetraStereo.Combinatorics.UniversalMolClarHiddenPauli

@[expose] public section

/-! # The optimal exponential rate is attained by repeating the ordinary Z basis -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

def commonZ (I : Type*) := Physical.setting (fun _ : Sites I => false)

omit [Fintype I] in
theorem all_z_allowed : Permit E .potential (commonZ I) :=
  constant_right _ (fun _ _ => rfl)

omit [Fintype I] in
theorem all_z_basis : Product.Basis (commonZ I) := Physical.basis _

theorem Exposure.all_z {k : ℕ} (t : Exposure n 1 (commonZ I) v w)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (h : (5/3:ℝ)^n / 2 ≤ (k:ℝ)) : Enough (commonZ I) v w k := by
  apply (t.samples all_z_basis hv hw k).2
  rw [mul_one]
  have e := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (3/5)^n by positivity)
  rwa [div_mul_eq_mul_div,←mul_pow,show (5/3:ℝ)*(3/5)=1 by norm_num,one_pow] at e

theorem Layout.z_exposure {J : Type*} [Fintype J] {l : Layout I J n}
    (v : l.Valid E) (pos : 0 < n) :
    Exposure n 1 (commonZ I) (l.cat false) (l.cat true) := by
  let a : Bits I := fun _ => false
  have g := l.xz_exposure v pos a (right_potential a (fun _ _ => rfl))
  have m : l.visible a = 1 := by
    refine prod_eq_one fun k _ => ?_
    change fraction (hits (fun _ => colorOf false) false) = 1
    simpa [hits,agree,Tri] using fractions.2.2.2
  rw [m] at g
  exact g

structure CalibratedHard (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ)
    : Prop extends PauliHard E n v w where
  ordinary : Exposure n 1 (commonZ I) v w
  attainable : ∀ k : ℕ, (5/3:ℝ)^n / 2 ≤ (k:ℝ) → Enough (commonZ I) v w k

theorem calibrated_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (v : l.Valid E) (pos : 0 < n) : CalibratedHard E n (l.cat false) (l.cat true) :=
  ⟨pauli_layout v pos,Layout.z_exposure v pos,
    fun _ => (Layout.z_exposure v pos).all_z (l.energy pos false) (l.energy pos true)⟩

theorem calibrated_sextets (pos : 0 < n) (h : Sextets E n) :
    ∃ v w, CalibratedHard E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,calibrated_layout e pos⟩

assert_kernel_only all_z_allowed
assert_kernel_only Layout.z_exposure
assert_kernel_only calibrated_sextets

end
end TetraStereo.Clar.Hidden
