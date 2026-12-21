module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityCross

@[expose] public section

/-! # Calibrated cross amplitudes of a balanced Pauli hexagon -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

theorem scale_exact :
    (Real.sqrt 240 : ℂ) * scale false * scale true = 1 := by
  have v (b : Bool) : scale b = (‖scale b‖:ℂ) := by
    have d : 0 < den b := by cases b <;> norm_num [den]
    unfold scale
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [v false,v true,←Complex.ofReal_mul,←Complex.ofReal_mul,scale_both,Complex.ofReal_one]

def cross (F : Site → Bool → Bra) (z : Site → Bool) :=
  conj (block F false z) * block F true z

theorem parts (z : Site → Bool) :
    Real.sqrt 240 * (cross F z).re =
      Complex.normSq (term F false z) - Complex.normSq (term F true z) ∧
    Real.sqrt 240 * (cross F z).im =
      -2 * (conj (term F false z) * term F true z).im := by
  let A := term F false z
  let B := term F true z
  have e : (Real.sqrt 240 : ℂ) * cross F z = conj (A+B)*(A-B) := by
    calc
      _ = ((Real.sqrt 240:ℂ)*scale false*scale true) * (conj (A+B)*(A-B)) := by
        simp only [cross,block,Bool.false_eq_true,ite_false,ite_true,map_mul,scale_real,A,B]
        ring
      _ = _ := by rw [scale_exact,one_mul]
  have u := congrArg Complex.re e
  have v := congrArg Complex.im e
  simp [A,B] at u v
  simp only [Complex.normSq_apply]
  constructor
  · linarith
  simp
  linarith

theorem regular (p : Palette F C) (e : hits C false = hits C true)
    (z : Site → Bool) (q : Straight (conj (term F false z) * term F true z)) :
    Regular (binaryBase true) (block F false z) (block F true z) := by
  have h := parts (F := F) z
  have r : Real.sqrt 240 ≠ 0 := by positivity
  have m : (cross F z).re = 0 ∨ (conj (term F false z)*term F true z).re = 0 := by
    by_cases u : term F false z = 0
    · exact .inr (by simp [u])
    by_cases v : term F true z = 0
    · exact .inr (by simp [v])
    left
    apply Or.resolve_left _ r
    apply mul_eq_zero.mp
    rw [h.1,level_nonzero p _ _ u,level_nonzero p _ _ v,level,level,e,sub_self]
  have k : (cross F z).im = 0 ∨ (conj (term F false z)*term F true z).re = 0 :=
    q.symm.imp_left fun i => (mul_eq_zero.mp (h.2.trans (by rw [i,mul_zero]))).resolve_left r
  have w : Straight (cross F z) := by
    by_cases u : term F false z = 0
    · exact .inr ((mul_eq_zero.mp (h.2.trans (by simp [u]))).resolve_left r)
    by_cases v : term F true z = 0
    · exact .inr ((mul_eq_zero.mp (h.2.trans (by simp [v]))).resolve_left r)
    left
    exact (mul_eq_zero.mp (h.1.trans (by rw [level_nonzero p _ _ u,level_nonzero p _ _ v,
      level,level,e,sub_self]))).resolve_left r
  refine ⟨w,?_⟩
  intro x y
  have t : (conj (term F false z)*term F true z).re = 0 := by
    by_contra ne
    have a : cross F z = 0 := Complex.ext (m.resolve_right ne) (k.resolve_right ne)
    exact mul_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr x) y a
  have eq : ‖term F false z + term F true z‖ = ‖term F false z - term F true z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply] at t ⊢
    linarith
  simp only [block,ite_true,Bool.false_eq_true,ite_false,norm_mul,dom_scale,eq,mul_assoc]

assert_kernel_only regular

end
end TetraStereo.Clar.Affinity
