module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSchedule

@[expose] public section

/-! # A common posterior contrast for all potential Pauli measurements -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri}

/-- In an informative output the absolute posterior bias at prior 1/2
is half the contrast. -/
def Contrast {K : Type*} (r : ℝ) (P Q : K → ℝ) : Prop :=
  ∀ z, P z = Q z ∨ |P z - Q z| = r * (P z + Q z)

def intensity (t : ℝ) : ℝ := 2*t / (1 + t^2)

theorem intensity_lt {t : ℝ} (h : 0 < t) (g : t < 1) : t < intensity t := by
  unfold intensity
  rw [lt_div_iff₀ (by positivity)]
  have e : 1 + t^2 < 2 := by nlinarith only [h,g]
  exact (mul_lt_mul_of_pos_left e h).trans_eq (mul_comm _ _)

theorem contrast_identity {a b t : ℝ} (p : 0 ≤ a) (q : 0 ≤ b)
    (h : (Real.sqrt a - Real.sqrt b)^2 = 2*t*(|a-b|/2)) :
    a = b ∨ |a-b| = intensity t * (a+b) := by
  by_cases c : a = b
  · exact .inl c
  right
  have e : (Real.sqrt a - Real.sqrt b)^2 * (Real.sqrt a + Real.sqrt b)^2 = |a-b|^2 := by
    rw [←mul_pow,mul_comm _ (Real.sqrt a + _),←sq_sub_sq,Real.sq_sqrt p,Real.sq_sqrt q,sq_abs]
  have u : (Real.sqrt a - Real.sqrt b)^2 + (Real.sqrt a + Real.sqrt b)^2 = 2*(a+b) := by
    linarith only [Real.sq_sqrt p,Real.sq_sqrt q]
  rw [intensity,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show |a-b| ≠ 0 from abs_ne_zero.mpr (sub_ne_zero.mpr c))
  rw [h] at e u
  linarith only [e,congrArg (t*|a-b| * ·) u]

theorem Layout.contrast (h : l.localCalibration F) :
    Contrast (intensity (binaryBase true ^ n))
      (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) := by
  rw [seen_row,seen_row]
  intro z
  apply contrast_identity (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  simp only [l.interference,phase,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,←sub_eq_add_neg,visibility]
  exact split_identity (pow_nonneg (binary_pos true).le n)
    (pow_le_one₀ (binary_pos true).le (binary_lt true).le) (l.calibrated h z)

theorem Layout.mode_contrast {E : I → I → Prop} {W : Bits I → Product.Row (Sites I)}
    (v : l.Valid E) (p : Permit E .potential W) :
    Contrast (intensity (binaryBase true ^ n)) (seen W (l.cat false)) (seen W (l.cat true)) := by
  cases p with
  | pXYZ C h =>
    apply l.contrast (F := fun i => XYZ.gate (C i))
    intro k z
    have e := Layout.balance v h k
    exact Affinity.regular (l.head_palette (palette_xyz C) k) e z ((l.indexed C k).cross e z)
  | pBinary a h =>
    apply l.contrast (F := fun i => Physical.bra (a i))
    intro k z
    have r : RealRows ((l.groups (gauge fun i => Physical.bra (a i))).1 k) :=
      fun i => physical_real a (l.sites (.inl (k,i)))
    exact Affinity.regular (l.head_palette (palette_physical a) k) (Layout.balance v h k) z
      (Or.inr (real_straight r z))

assert_kernel_only Layout.mode_contrast

end
end TetraStereo.Clar.Hidden
