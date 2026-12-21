module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenProfile

@[expose] public section

/-! # Exact visibility and Hellinger loss from the local profiles -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri}

/-- The visible fraction u of the potential-setting bound. -/
structure Exposure (n : ℕ) (u : ℝ) (W : Bits I → Product.Row (Sites I))
    (v w : Bits I → ℂ) : Prop where
  tv : variation (seen W v) (seen W w) = binaryBase true ^ n * u
  mass : 1 - affinity (seen W v) (seen W w) = (3/5:ℝ)^n * u

theorem Layout.exact_tv (f : ∀ i, Frame (F i)) (h : l.localCalibration F) :
    2 * variation (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) =
      (∏ k, Hidden.profile ((l.groups (gauge F)).1 k) false) +
      (∏ k, Hidden.profile ((l.groups (gauge F)).1 k) true) := by
  rw [←l.profile f h,←l.profile f h,←sum_add_distrib,seen_row,seen_row,variation,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [quadrature_double]
  simp only [table,l.interference,phase,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,←sub_eq_add_neg,Nat.cast_ofNat,visibility,Layout.signalAt]

theorem Layout.exact_root (h : l.localCalibration F) :
    rootLoss (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) =
      2 * (binaryBase true ^ n) * variation (seen (row F) (l.cat false))
        (seen (row F) (l.cat true)) := by
  rw [seen_row,seen_row,rootLoss,variation,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [table,l.interference,phase,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,←sub_eq_add_neg,Nat.cast_ofNat,visibility]
  exact split_identity (pow_nonneg (binary_pos true).le n)
    (pow_le_one₀ (binary_pos true).le (binary_lt true).le) (l.calibrated h z)

theorem Layout.exposure (pos : 0 < n) (f : ∀ i, Frame (F i)) (h : l.localCalibration F)
    (p : Fin n → Bool → ℝ)
    (t : ∀ k b, Hidden.profile ((l.groups (gauge F)).1 k) b = binaryBase true * p k b) :
    Exposure n (((∏ k, p k false) + (∏ k, p k true))/2)
      (row F) (l.cat false) (l.cat true) := by
  have a := l.exact_tv f h
  simp only [t,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at a
  have r := l.exact_root h
  have u (b) : Distribution (seen (row F) (l.cat b)) := by
    rw [seen_row]
    exact table_dist f (l.energy pos b)
  rw [rootLoss_eq (u false) (u true)] at r
  constructor
  · linarith
  rw [←dom_base,←pow_mul,mul_comm 2 n,pow_mul]
  linarith only [r,congrArg (binaryBase true ^ n * ·) a]

theorem Exposure.samples {u : ℝ} {W : Bits I → Product.Row (Sites I)}
    {v w : Bits I → ℂ} (e : Exposure n u W v w) (basis : Product.Basis W)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (k : ℕ) :
    (Enough W v w k → 1 - Real.sqrt (8/9) ≤ k * ((3/5:ℝ)^n * u)) ∧
    (1/2 ≤ k * ((3/5:ℝ)^n * u) → Enough W v w k) := by
  rw [←e.mass]
  exact ⟨fun h => (needed basis hv hw h).2,enough basis hv hw⟩

assert_kernel_only Layout.exposure
assert_kernel_only Exposure.samples

end
end TetraStereo.Clar.Hidden
