module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenScale
public import TetraStereo.Combinatorics.UniversalMolClarHiddenExposure

@[expose] public section

/-! # Exact distinguishability under the chart's fixed XYZ setting -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop} {l : Layout I J n}

def residueRate (b : Bool) : ℝ := if b then 1/3 else 1

def stripedRate (n : ℕ) : ℝ := (1 + (1/3:ℝ)^n)/2

theorem xyz_profile {G : Site → Bool → Bra} {C : Site → Tri}
    (p : Palette G C) (e : hits C false = hits C true)
    (u : hits C false = 1) (w : Bright G C) (h : Indexed G C)
    (d : Coherent G) (b : Bool) :
    profile G b = binaryBase true * residueRate b := by
  have i := real_joint p e w
  have j := imaginary_joint p e w h d
  have t : joint (hits C false) = 4 := by norm_num [joint,u,commonSize]
  rw [t] at i j
  apply mul_left_cancel₀ (show Real.sqrt 240 ≠ 0 by positivity)
  have z : Real.sqrt 240 * binaryBase true = 12 := by
    rw [binaryBase,ite_eq_left rfl,mul_div_cancel₀ _ (by positivity)]
  rw [←mul_assoc,z]
  cases b <;> simp only [profile,quadrature,Bool.false_eq_true,ite_false,ite_true,
    sum_add_distrib,sum_sub_distrib,residueRate] <;> linarith only [i,j]

theorem Layout.stripe_profile (v : l.Valid E) (c : Chart E) (k : Fin n) (b : Bool) :
    Hidden.profile ((l.groups (XYZRows (XYZ.shade c))).1 k) b = binaryBase true * residueRate b := by
  have e := Layout.balance v (painted c) k
  exact xyz_profile (l.head_palette (palette_xyz _) k) e (Layout.one_color v c k)
    (l.bright _ k) (l.indexed _ k)
    (coherent (l.canonical _ k) (Layout.distinct v c k) e (Layout.positive v c k)) b

variable [Fintype I] [Fintype J]

theorem Layout.stripe_exposure (v : l.Valid E) (pos : 0 < n) (c : Chart E) :
    Exposure n (stripedRate n) (XYZ.setting c) (l.cat false) (l.cat true) := by
  let C := XYZ.shade c
  let F := fun i => XYZ.gate (C i)
  have f (i) : Frame (F i) := (rows_unit (XYZ.physical_basis c) i).1
  have h : l.localCalibration F := by
    intro k z
    have e := Layout.balance v (painted c) k
    exact Affinity.regular (l.head_palette (palette_xyz C) k) e z ((l.indexed C k).cross e z)
  have r := l.exposure pos f h (fun _ => residueRate) (Layout.stripe_profile v c)
  simp only [prod_const,card_univ,Fintype.card_fin,residueRate,
    Bool.false_eq_true,ite_false,ite_true,one_pow] at r
  exact r

theorem stripe_enough {v w : Bits I → ℂ} {k : ℕ} (c : Chart E)
    (e : Exposure n (stripedRate n) (XYZ.setting c) v w)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (h : (5/3:ℝ)^n ≤ (k:ℝ)) : Enough (XYZ.setting c) v w k := by
  apply (e.samples (XYZ.physical_basis c) hv hw k).2
  have d : 1/2 ≤ stripedRate n := by
    unfold stripedRate
    linarith only [show (0:ℝ) ≤ (1/3)^n by positivity]
  refine d.trans ?_
  rw [←mul_assoc]
  apply le_mul_of_one_le_left (by linarith) _
  have t := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (3/5)^n by positivity)
  rwa [←mul_pow,show (5/3:ℝ)*(3/5)=1 by norm_num,one_pow] at t

assert_kernel_only Layout.stripe_exposure
assert_kernel_only stripe_enough

end
end TetraStereo.Clar.Hidden
