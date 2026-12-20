module

public import TetraStereo.HollowHighCheck

@[expose] public section

/-! Effective denominators and the restart implication for the marked moment
argument. No equality classification is required for this reduction. -/
open Set MeasureTheory
namespace Hollow.HighCheck
open Diameter Hollow.Integral.Descent

theorem coefficient {W G I : ℝ} (wp : 0 ≤ W) (gp : 0 ≤ G) (ip : 0 ≤ I)
    (iw : I ≤ W^2) (ig : I ≤ G^2) (n : ℕ) :
    I^(n+1) * (max G W)^n ≤ (G^2)^(n+1)*W^n := by
  rcases le_total G W with h|h
  · rw [max_eq_right h]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ip ig _) (pow_nonneg wp _)
  rw [max_eq_left h]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ip iw _)
    (pow_nonneg gp _)) ?_
  calc
    _ = (W*G)^n * W^(n+2) := by rw [mul_pow]; ring
    _ ≤ (W*G)^n * G^(n+2) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ wp h _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem new_mark {G D p q c A : ℝ} (gp : 0 < G) (gd : G ≤ D)
    (lo : 1/D ≤ p) (pq : p ≤ q) (up : q ≤ 1) (slope : c*p ≤ 1)
    (lift : A*D ≤ (2*(p+q)+c*(q^2-p^2))*(G^2)^2) :
    A ≤ (G*(G+1))^2 := by
  have dp := gp.trans_le gd
  have pp := (one_div_pos.mpr dp).trans_le lo
  have left := (div_le_iff₀ dp).mp lo
  have du : 1 ≤ D := left.trans (by linarith only [mul_le_mul_of_nonneg_right (pq.trans up) dp.le])
  have a : (2*(p+q)+c*(q^2-p^2))*p ≤ (p+1)^2 := by
    linarith only [mul_le_mul_of_nonneg_right slope
      (sub_nonneg.mpr (pow_le_pow_left₀ pp.le pq 2)),
      pow_le_pow_left₀ (add_nonneg pp.le (pp.le.trans pq)) (add_le_add_right up p) 2]
  have b : (2*(p+q)+c*(q^2-p^2))*D ≤ (D+1)^2 := by
    apply (mul_le_mul_iff_left₀ pp).mp
    linarith only [mul_le_mul_of_nonneg_right a dp.le,
      mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr ((pq.trans up).trans du))]
  have z : (D+1)*G^2 ≤ D*(G*(G+1)) := by
    linarith only [mul_le_mul_of_nonneg_right gd gp.le]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos dp)).mp
  linarith only [mul_le_mul_of_nonneg_right lift dp.le,
    mul_le_mul_of_nonneg_right b (sq_nonneg (G^2)),pow_le_pow_left₀ (by positivity) z 2]

/-- m is a lower bound on normalized masses of appended projections, and
at top rank the normalized mass of the original body. -/
theorem restart {d G : ℕ} {P : Set (Space d)} {D : ℝ} (m : ℕ → ℝ)
    (hd : 2 ≤ d) (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice d) (interior P))
    (g : 6 ≤ G) (gd : (G:ℝ) ≤ D) (dg : 3*D ≤ (G:ℝ)^2)
    (w : WidthAt P (1+2/D))
    (lift : ∀ i, 2 ≤ i → i ≤ d → ∀ Q : Set (Space i), Image P Q →
      m i * D^(i-1) ≤ (i.factorial : ℝ) * volume.real Q * ((G:ℝ)^2)^i)
    (big : (f G (d-1) : ℝ)^2 ≤ m d) :
    ∃ i, 2 ≤ i ∧ i < d ∧ m i < f G i := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have dp : 0 < D := by linarith
  by_contra! bad
  have lo : ∀ i, 2 ≤ i → i < d → ∀ Q : Set (Space i),
      Image P Q → Floor G D i (volume.real Q) := by
    intro i hi li Q im
    apply le_trans _ (lift i hi li.le Q im)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg dp.le _)
    refine le_trans ?_ (bad i hi li)
    have id : f G i = f G (i-1)*(f G (i-1)+1) := by
      exact (congrArg (f G) (show i=i-1+1 by omega)).trans (f.eq_2 _ _)
    rw [id]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (f G (i-1))]
  exact (wide hd hk cv full hol g gd dg w lo).not_ge
    ((mul_le_mul_of_nonneg_right big (pow_nonneg dp.le _)).trans
      (lift d hd le_rfl P (Image.self _)))

end Hollow.HighCheck
assert_kernel_only Hollow.HighCheck.coefficient
#print axioms Hollow.HighCheck.coefficient
assert_kernel_only Hollow.HighCheck.new_mark
#print axioms Hollow.HighCheck.new_mark
assert_kernel_only Hollow.HighCheck.restart
#print axioms Hollow.HighCheck.restart
