module

public import TetraStereo.HollowIntegral

@[expose] public section

/-!
# The small planar image case in dimension four

The proof only needs hollow fibers, a fixed diameter bound and a fixed
normalization. This avoids the non-hollow planar area bound of LTTZ §5.
-/

namespace Hollow.Integral

/-- A planar hollow fiber of width u has area at most 121/20 if the
ambient diameter is at most 11/2. Inputs are Fubini and hollow flatness. -/
theorem fiber_bound {u F : ℝ} (chord : F ≤ u*(11/2))
    (flat : 1 < u → u ≤ 2 → 2*(u-1)*F ≤ u^2)
    (wide : 2 ≤ u → F ≤ 2) : F ≤ 121/20 := by
  rcases le_total u (11/10) with h | h
  · linarith
  rcases le_total 2 u with k | k
  · linarith only [wide k]
  apply (mul_le_mul_iff_right₀ (show 0 < u-1 by linarith)).mp
  linarith only [flat (by linarith) k, mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 11-u by linarith)]

/-- Integral of 2t(1+c(1-t))² from 0 to M. -/
noncomputable def moment (M c : ℝ) : ℝ :=
  M^2 + c*(2*M^2 - 4*M^3/3) + c^2*(M^2-4*M^3/3+M^4/2)

theorem moment_secant {M c A I : ℝ} (lo : 1 < M) (cz : 0 ≤ c) (hi : c*(M-1) ≤ 1)
    (ap : 0 ≤ A) (integral : I ≤ A * moment M c) :
    I ≤ A*M^2 ∨ 6*(M-1)^2*I ≤ A*M^4 := by
  have cv : 0 ≤ M^2-4*M^3/3+M^4/2 := by
    linarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (3*M-4)), sq_nonneg M]
  have gap := mul_nonneg (mul_nonneg (mul_nonneg ap cz) (sub_nonneg.mpr hi))
    (mul_nonneg (sub_nonneg.mpr lo.le) cv)
  have t := mul_le_mul_of_nonneg_left integral (sq_nonneg (M-1))
  unfold moment at t
  by_cases h : 6*(M-1)^2*(A*M^2) ≤ A*M^4
  · right
    linarith only [t,gap,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)]
  · left
    push Not at h
    apply (mul_le_mul_iff_right₀ (show 0 < (M-1)^2 from sq_pos_of_pos (by linarith))).mp
    linarith only [t,gap,mul_le_mul_of_nonneg_left h.le
      (mul_nonneg cz (sub_nonneg.mpr lo.le))]

theorem mid_moment {M A I : ℝ} (lo : 5/3 ≤ M) (hi : M ≤ 7/3) (ap : 0 ≤ A)
    (area : 200*M*(197*M-297)*A ≤ 297^2*(M-1)^2)
    (line : ∃ c, 0 ≤ c ∧ c*(M-1) ≤ 1 ∧ I ≤ A * moment M c) :
    I < 58/5 := by
  obtain ⟨c,cz,ch,integ⟩ := line
  have mp : 0 < M := by linarith
  have de : 0 < 197*M-297 := by linarith
  have sec := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  rcases moment_secant (by linarith) cz ch ap integ with h | h
  · have b : 5*297^2*M*(M-1)^2 < 58*200*(197*M-297) := by
      linarith only [lo,hi,mul_nonneg sec (show 0 ≤ M+2 by linarith)]
    apply (mul_lt_mul_iff_right₀ de).mp
    linarith only [b,mul_le_mul_of_nonneg_left area mp.le,
      mul_le_mul_of_nonneg_left h de.le]
  · have b : 5*297^2*M^3 < 58*1200*(197*M-297) := by
      linarith only [lo,hi,mul_nonneg sec (show 0 ≤ M+4 by linarith)]
    apply (mul_lt_mul_iff_right₀ (mul_pos de (sq_pos_of_pos (show 0 < M-1 by linarith)))).mp
    linarith only [mul_lt_mul_of_pos_left b (sq_pos_of_pos (show 0 < M-1 by linarith)),
      mul_le_mul_of_nonneg_left area (pow_nonneg mp.le 3), mul_le_mul_of_nonneg_left h de.le]

/-- For a large maximum, the planar width lower bound 297/175 gives
a level area below 207/100. Input (3.3) uses this upper bound. -/
theorem high_moment {M c I : ℝ} (lo : 7/3 ≤ M) (cz : 0 ≤ c) (hi : c*(M-1) ≤ 1)
    (ratio : 7/2*(99/100)^2 ≤ 207/100*(1+c)^2)
    (line : 6*c^2*I ≤ 207/100*(1+c)^4) : I < 58/5 := by
  have low : 2/7 < c := by
    by_contra! e
    linarith only [ratio,pow_le_pow_left₀ (show 0 ≤ 1+c by linarith)
      (show 1+c ≤ 1+2/7 by linarith) 2]
  have up : c ≤ 3/4 := by linarith only [hi,mul_le_mul_of_nonneg_left lo cz]
  have pq : (1+c)^2 ≤ 81*c/14 := by
    linarith only [mul_nonneg (sub_nonneg.mpr low.le) (show 0 ≤ 7/2-c by linarith)]
  apply (mul_lt_mul_iff_right₀ (show 0 < c^2 from sq_pos_of_pos (by linarith))).mp
  linarith only [line,pow_le_pow_left₀ (sq_nonneg _) pq 2,
    sq_pos_of_pos (show 0 < c by linarith)]

/-- I is the integral of the square of the concave square root of
fiber area divided by 121/20. E is its level-one area.
Inputs are (3.2), (3.3), hollow planar area, and the trivial maximum bound. -/
structure PlanarMoment (I : ℝ) : Prop where
  data : ∃ M E : ℝ, 0 ≤ M ∧ 0 ≤ E ∧ I ≤ 4*(99/100)^2*M^2 ∧
    (5/3 ≤ M → M ≤ 7/3 →
      200*M*(197*M-297)*E ≤ 297^2*(M-1)^2 ∧
      ∃ c, 0 ≤ c ∧ c*(M-1) ≤ 1 ∧ I ≤ E * moment M c) ∧
    (7/3 ≤ M → ∃ c, 0 ≤ c ∧ c*(M-1) ≤ 1 ∧
      7/2*(99/100)^2 ≤ 207/100*(1+c)^2 ∧ 6*c^2*I ≤ 207/100*(1+c)^4)

theorem small_image {W : ℝ} (h : PlanarMoment (W/(121/20))) : W < 71 := by
  obtain ⟨M,E,mp,ep,v,mid,high⟩ := h.data
  rcases le_total M (5/3) with lo | lo
  · linarith only [v,pow_le_pow_left₀ mp lo 2]
  rcases le_total M (7/3) with hi | hi
  · obtain ⟨area,line⟩ := mid lo hi
    linarith only [mid_moment lo hi ep area line]
  obtain ⟨c,cz,ch,r,l⟩ := high hi
  linarith only [high_moment hi cz ch r l]

end Hollow.Integral

assert_kernel_only Hollow.Integral.fiber_bound
assert_kernel_only Hollow.Integral.moment_secant
assert_kernel_only Hollow.Integral.mid_moment
assert_kernel_only Hollow.Integral.high_moment
assert_kernel_only Hollow.Integral.small_image
#print axioms Hollow.Integral.fiber_bound
#print axioms Hollow.Integral.small_image
