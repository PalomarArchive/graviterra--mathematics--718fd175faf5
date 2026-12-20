module

public import TetraStereo.HollowClippedDescent

@[expose] public section

/-! # From finite supporting-line estimates to the chord interfaces

The only fields involving affine majorants are the two inequalities
at the *same slope* c. Endpoint extrapolation is derived here. -/

namespace Hollow.Integral.Clipped

theorem endpoints {k c : ℝ} (hk : 1 < k) (nc : 0 ≤ c) (hc : c ≤ 1/(k-1)) :
    F k c ≤ k ∨ 3*(k-1)^2*F k c ≤ k^3 := by
  have kp : 0 < k := by linarith
  have dp := sub_pos.mpr hk
  have hn : 0 ≤ 1-k+k^2/3 := by linarith [sq_nonneg (k-3/2)]
  rcases le_total (2-k+(1-k+k^2/3)*c) 0 with h | h
  · left
    unfold F
    linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg kp.le nc) h]
  right
  let u := 1/(k-1)
  have pos : 0 ≤ u := nc.trans hc
  have q : 0 ≤ 2-k+(1-k+k^2/3)*(u+c) := by linarith only [h,mul_nonneg hn pos]
  have top : F k c ≤ F k u := by
    unfold F
    change c ≤ u at hc
    linarith only [mul_nonneg (mul_nonneg kp.le (sub_nonneg.mpr hc)) q]
  refine (mul_le_mul_of_nonneg_left top (by positivity : 0 ≤ 3*(k-1)^2)).trans_eq ?_
  unfold F u
  field_simp
  ring

/-- k is the diameter, E the area of the unit chord set in a longest
direction, and R any known upper bound for k. The planar image has area
at least (7/2)s² and the chord set has width at least 3s(1-1/k). -/
structure Levels (V s R : ℝ) : Prop where
  data : ∃ k E : ℝ, k ≤ R ∧ 0 ≤ E ∧
    (k ≤ 9/4 → 2*V ≤ (9/4)^3) ∧
    (1 < k → ∀ v : ℝ, 1 < v → v ≤ 2 → v*k ≤ 3*s*(k-1) →
      2*(v-1)*E ≤ v^2) ∧
    (1 < k → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(k-1) ∧
      7/2*s^2 ≤ E*(1+c)^2 ∧ V ≤ E*F k c)

theorem Levels.slice {V s R : ℝ} (h : Levels V s R) (sp : 3/5 < s) :
    Slice V s R := by
  obtain ⟨j,E,r,ep,torus,flat,line⟩ := h.data
  refine ⟨j,r,torus,?_,?_⟩
  · intro jl low
    have jp : 0 < j := by linarith
    have den : 0 < (3*s-1)*j-3*s := by
      linarith only [sp, mul_nonneg (show 0 ≤ 3*s-1 by linarith) (sub_nonneg.mpr jl)]
    have v1 : 1 < 3*s*(j-1)/j := by rw [lt_div_iff₀ jp]; linarith only [den]
    have v2 : 3*s*(j-1)/j ≤ 2 := by rw [div_le_iff₀ jp]; linarith only [low,jl]
    have bound := flat (by linarith) _ v1 v2 (le_of_eq (div_mul_cancel₀ _ jp.ne'))
    field_simp at bound
    obtain ⟨c,nc,up,_,v⟩ := line (by linarith)
    rcases endpoints (by linarith : 1 < j) nc up with p | p
    · left
      have vol := v.trans (mul_le_mul_of_nonneg_left p ep)
      linarith only [bound, mul_le_mul_of_nonneg_left vol den.le]
    · right
      have vol : 3*(j-1)^2*V ≤ E*j^3 := by
        linarith only [mul_le_mul_of_nonneg_left p ep,
          mul_le_mul_of_nonneg_left v (sq_nonneg (j-1))]
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (show 0 < j-1 by linarith))).mp
      linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg j),
        mul_le_mul_of_nonneg_left vol den.le]
  · intro high
    have jl : 1 < j := by
      by_contra! e
      linarith only [high,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr sp.le)]
    have bound := flat jl (9/5) (by norm_num) (by norm_num) (by linarith only [high])
    obtain ⟨c,cz,cj,cb,cv⟩ := line jl
    have cap : E ≤ 81/40 := by linarith only [bound]
    refine ⟨c,cz,cj,?_,?_⟩
    · by_contra! h
      linarith only [cb,mul_le_mul_of_nonneg_right cap (sq_nonneg (1+c)),sq_nonneg s,
        mul_pos (show 0 < 21/16*s-(1+c) by linarith)
          (show 0 < 21/16*s+(1+c) by linarith)]
    have fn : 0 ≤ F j c := by
      simpa [F] using increasing c (show 0 ≤ j by linarith)
    linarith only [cv,mul_le_mul_of_nonneg_right cap fn]

/-- Integral of (1+c(1-t))³ over [0,J]. -/
noncomputable def G (J c : ℝ) := J*(1+(3-3*J/2)*c+(3-3*J+J^2)*c^2+
  (1-3*J/2+J^2-J^3/4)*c^3)

theorem cubic_cap {J c : ℝ} (hj : 3 ≤ J) (nc : 0 ≤ c) (hc : c ≤ 1/(J-1)) :
    G J c ≤ J := by
  have jp : 0 < J := by linarith
  have dp : 0 < J-1 := by linarith
  have upper := (le_div_iff₀ dp).mp hc
  have q : 0 ≤ 3-3*J+J^2 := by linarith [sq_nonneg (J-3/2)]
  have a : 0 ≤ 3*J/2-3-(3-3*J+J^2)*c := by
    apply nonneg_of_mul_nonneg_right _ dp
    linarith only [mul_le_mul_of_nonneg_left upper q,mul_nonneg jp.le (sub_nonneg.mpr hj)]
  have b : 0 ≤ -(1-3*J/2+J^2-J^3/4) := by
    linarith only [mul_nonneg (show 0 ≤ J-2 by linarith)
      (show 0 ≤ J^2-2*J+2 by linarith [sq_nonneg (J-1)])]
  unfold G
  linarith only [mul_nonneg (mul_nonneg jp.le nc) a,mul_nonneg
    (mul_nonneg jp.le (pow_nonneg nc 3)) b]

theorem cubic_zero (J c : ℝ) : 4*c*G J c ≤ (1+c)^4 := by
  unfold G
  linarith only [sq_nonneg ((1+c-c*J)^2)]

/-- Raw supporting-line data in four dimensions and below. -/
structure Levels4 (Y x m : ℝ) : Prop where
  data : ∃ D : ℝ, 0 ≤ D ∧
    (∀ a : ℝ, m*x ≤ a → 2 ≤ a → 2*(m^4*Y) ≤ a^4) ∧
    (17/5 ≤ m*x → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(m*x-1) ∧
      m^3*(43/6) ≤ D*(1+c)^3 ∧ m^4*Y ≤ D*G (m*x) c) ∧
    (17/5 ≤ m*x → ∀ s, 3/5 < s → s ≤ m-1/x → Levels D s (2*(m*x)-2))

theorem Levels4.at_scale {Y x m : ℝ} (h : Levels4 Y x m) : FourAt Y x m := by
  obtain ⟨D,d,torus,line,test⟩ := h.data
  refine ⟨D,torus,?_,fun l s sl sh => (test l s sl sh).slice sl,?_⟩
  · intro l
    obtain ⟨c,nc,up,_,vol⟩ := line l
    linarith only [vol,mul_le_mul_of_nonneg_left
      (cubic_cap (by linarith : 3 ≤ m*x) nc up) d]
  intro l ml ds
  obtain ⟨c,nc,up,area,vol⟩ := line (by linarith)
  refine ⟨c,nc,(le_div_iff₀ (show 0 < m*x-1 by linarith)).mp up,?_,?_⟩
  · linarith only [area,pow_le_pow_left₀ (by norm_num) ml 3,
      mul_le_mul_of_nonneg_right ds (pow_nonneg (show 0 ≤ 1+c by linarith) 3)]
  linarith only [mul_le_mul_of_nonneg_right vol nc,
    mul_le_mul_of_nonneg_left (cubic_zero (m*x) c) d,
    mul_le_mul_of_nonneg_right ds (pow_nonneg (show 0 ≤ 1+c by linarith) 4)]

end Hollow.Integral.Clipped

assert_kernel_only Hollow.Integral.Clipped.endpoints
assert_kernel_only Hollow.Integral.Clipped.Levels.slice
assert_kernel_only Hollow.Integral.Clipped.cubic_cap
assert_kernel_only Hollow.Integral.Clipped.cubic_zero
assert_kernel_only Hollow.Integral.Clipped.Levels4.at_scale
#print axioms Hollow.Integral.Clipped.Levels.slice
#print axioms Hollow.Integral.Clipped.Levels4.at_scale
