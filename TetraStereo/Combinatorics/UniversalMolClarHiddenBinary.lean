module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenExposure
public import TetraStereo.Combinatorics.UniversalMolClarAffinityImaginary

@[expose] public section

/-! # Exact visibility for every potential X/Z mask -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri}

private theorem physical_bright (a b u v : Bool) :
    link (fun x => Physical.bra a u (!x))
      (fun x => if x then -Physical.bra b v x else Physical.bra b v x) ≠ 0 ↔
      (colorOf a = colorOf b → u ≠ v) := by
  cases a <;> cases b <;> cases u <;> cases v <;>
    norm_num [link,Physical.bra,colorOf,Quantum.Dimer.d_sq,Quantum.Dimer.d_ne]

omit [Fintype I] [Fintype J] in
theorem Layout.physical_bright (a : Bits I) (k : Fin n) :
    Bright ((l.groups (gauge fun i => Physical.bra (a i))).1 k)
      ((l.groups fun i => colorOf (a i)).1 k) := by
  intro i j u v
  exact Hidden.physical_bright (a (.inr (l.R (.inl (k,i))))) (a (.inl (l.L (.inl (k,j))))) u v

def fraction (h : ℕ) : ℝ := (16 - 2 * joint h)/12

theorem fractions : fraction 0 = 0 ∧ fraction 1 = 2/3 ∧ fraction 2 = 1 ∧ fraction 3 = 1 := by
  norm_num [fraction,joint,commonSize]

theorem real_profile {G : Site → Bool → Bra} {C : Site → Tri}
    (p : Palette G C) (e : hits C false = hits C true) (w : Bright G C) (r : RealRows G)
    (b : Bool) : profile G b = binaryBase true * fraction (hits C false) := by
  have u := real_joint p e w
  simp [profile,quadrature,imaginary_zero r]
  unfold binaryBase fraction
  rw [ite_eq_left rfl,←u]
  have h : Real.sqrt 240 ≠ 0 := by positivity
  field_simp

def Layout.visible (a : Bits I) := ∏ k,
  fraction (hits ((l.groups fun i => colorOf (a i)).1 k) false)

theorem Layout.xz_exposure {E : I → I → Prop} (v : l.Valid E) (pos : 0 < n) (a : Bits I)
    (p : Potential E fun i => colorOf (a i)) :
    Exposure n (l.visible a) (Physical.setting a) (l.cat false) (l.cat true) := by
  let C : Sites I → Tri := fun i => colorOf (a i)
  let F : Sites I → Bool → Bra := fun i => Physical.bra (a i)
  have f (i) : Frame (F i) := (rows_unit (Physical.basis a) i).1
  have r (k : Fin n) : RealRows ((l.groups (gauge F)).1 k) :=
    fun i => physical_real a (l.sites (.inl (k,i)))
  have h : l.localCalibration F := fun k z =>
    Affinity.regular (l.head_palette (palette_physical a) k) (Layout.balance v p k) z
      (Or.inr (real_straight (r k) z))
  let t (k : Fin n) (_ : Bool) := fraction (hits ((l.groups C).1 k) false)
  have j := l.exposure pos f h t (fun k => real_profile (l.head_palette (palette_physical a) k)
    (Layout.balance v p k) (l.physical_bright a k) (r k))
  change Exposure n ((l.visible a + l.visible a)/2) (Physical.setting a) _ _ at j
  rwa [show (l.visible a + l.visible a)/2 = l.visible a by ring] at j

assert_kernel_only fractions
assert_kernel_only Layout.xz_exposure

end
end TetraStereo.Clar.Hidden
