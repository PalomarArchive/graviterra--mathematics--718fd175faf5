module

public import TetraStereo.HollowIntegralFour

@[expose] public section

/-! A finite integration inequality in place of the four-dimensional
small planar projection dichotomy. The change from the line's zero to
the actual integration endpoint is essential in the middle range. -/

namespace Hollow.Integral.Clipped

/-- Integral of (1+c(1-t))² over the interval [0,k]. -/
noncomputable def F (k c : ℝ) := k*(1+(2-k)*c+(1-k+k^2/3)*c^2)

theorem increasing {x y : ℝ} (c : ℝ) (le : x ≤ y) : F x c ≤ F y c := by
  unfold F
  linarith only [mul_nonneg (sub_nonneg.mpr le)
    (sq_nonneg (1+c-c*(x+y)/2)),mul_nonneg (sub_nonneg.mpr le)
    (sq_nonneg (c*(y-x)))]

theorem decreasing {k b c : ℝ} (hk : 3 ≤ k) (le : b ≤ c) (up : c ≤ 1/(k-1)) :
    F k c ≤ F k b := by
  have kp : 0 < k := by linarith
  have den : 0 < k-1 := by linarith
  have u := (le_div_iff₀ den).mp up
  have h : 0 ≤ 1-k+k^2/3 := by linarith [sq_nonneg (k-3/2)]
  have small : (b+c)*(k-1) ≤ 2 := by
    linarith only [u,mul_le_mul_of_nonneg_right le den.le]
  have m : 0 ≤ k-2-(1-k+k^2/3)*(b+c) := by
    apply nonneg_of_mul_nonneg_right _ den
    linarith only [mul_le_mul_of_nonneg_left small h,mul_nonneg kp.le (sub_nonneg.mpr hk)]
  unfold F
  linarith only [mul_nonneg kp.le (mul_nonneg (sub_nonneg.mpr le) m)]

noncomputable def cmin (a : ℝ) := 21/16*(99/100*(1-1/a))-1

theorem finite_cap {a b k c J D : ℝ} (ap : 0 < a) (lo : a ≤ J) (hi : J ≤ b)
    (low : 3 ≤ k) (diam : k ≤ 2*J-2)
    (ratio : cmin J ≤ c) (cu : c ≤ 1/(k-1)) (line : 40*D ≤ 81*F k c)
    (bound : 81*b*F (2*b-2) (cmin a) < 40*71) : J*D < 71 := by
  have jp := ap.trans_le lo
  have ca : cmin a ≤ c := by
    apply le_trans _ ratio
    unfold cmin
    linarith only [one_div_le_one_div_of_le ap lo]
  have f := (decreasing low ca cu).trans
    (increasing (cmin a) (show k ≤ 2*b-2 by linarith only [hi,diam]))
  rcases le_total D 0 with d | d
  · linarith only [mul_nonpos_of_nonneg_of_nonpos jp.le d]
  linarith only [mul_le_mul_of_nonneg_left f (jp.trans_le hi).le,
    mul_le_mul_of_nonneg_left line (jp.trans_le hi).le,
    mul_le_mul_of_nonneg_right hi d,bound]

theorem middle {k c J D : ℝ} (lo : 47/10 ≤ J) (hi : J ≤ 11/2)
    (low : 3 ≤ k) (diam : k ≤ 2*J-2)
    (ratio : cmin J ≤ c) (cu : c ≤ 1/(k-1)) (line : 40*D ≤ 81*F k c) :
    J*D < 71 := by
  rcases le_total J 5 with u | l
  · exact finite_cap (by norm_num) lo u low diam ratio cu line (by norm_num [F,cmin])
  rcases le_total J (53/10) with u | s
  · exact finite_cap (by norm_num) l u low diam ratio cu line (by norm_num [F,cmin])
  exact finite_cap (by norm_num) s hi low diam ratio cu line (by norm_num [F,cmin])

end Hollow.Integral.Clipped

assert_kernel_only Hollow.Integral.Clipped.increasing
assert_kernel_only Hollow.Integral.Clipped.decreasing
assert_kernel_only Hollow.Integral.Clipped.finite_cap
assert_kernel_only Hollow.Integral.Clipped.middle
#print axioms Hollow.Integral.Clipped.middle

namespace Hollow.Integral.Clipped

theorem linear_cap {k c : ℝ} (hk : 5/2 ≤ k) (nc : 0 ≤ c) (hc : c ≤ 1/(k-1)) :
    F k c ≤ k := by
  have kp : 0 < k := by linarith
  have den : 0 < k-1 := by linarith
  have h : 0 ≤ 1-k+k^2/3 := by linarith [sq_nonneg (k-3/2)]
  have u := (le_div_iff₀ den).mp hc
  have m : 0 ≤ k-2-(1-k+k^2/3)*c := by
    apply nonneg_of_mul_nonneg_right _ den
    linarith only [mul_le_mul_of_nonneg_left u h,hk,sq_nonneg (k-5/2)]
  unfold F
  linarith only [mul_nonneg kp.le (mul_nonneg nc m)]

/-- Rank-three inputs with an explicit cap on its diameter, using the
finite integral of the affine majorant instead of extending it to zero. -/
structure Slice (D s R : ℝ) : Prop where
  data : ∃ k : ℝ, k ≤ R ∧
    (k ≤ 9/4 → 2*D ≤ (9/4)^3) ∧
    (9/4 ≤ k → k*(s-3/5) ≤ s →
      2*((3*s-1)*k-3*s)*D ≤ (3*s)^2*(k-1)^2 ∨
      6*((3*s-1)*k-3*s)*D ≤ (3*s)^2*k^2) ∧
    (s ≤ k*(s-3/5) → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(k-1) ∧
      21/16*s-1 ≤ c ∧ 40*D ≤ 81*F k c)

theorem Slice.cases {D s R : ℝ} (h : Slice D s R) (hs : 3/5 < s) (su : s ≤ 1) :
    D ≤ 729/128 ∨ 40*(s-3/5)*D ≤ 81*s ∨
    ∃ k c : ℝ, 5/2 ≤ k ∧ k ≤ R ∧ s ≤ k*(s-3/5) ∧ 0 ≤ c ∧ c ≤ 1/(k-1) ∧
      21/16*s-1 ≤ c ∧ 40*D ≤ 81*F k c := by
  obtain ⟨k,r,torus,plane,line⟩ := h.data
  rcases le_total k (9/4) with l | l
  · left
    linarith only [torus l]
  right
  rcases le_total (k*(s-3/5)) s with p | p
  · exact Or.inl (short_chord hs su l p (plane l p))
  obtain ⟨c,cc⟩ := line p
  refine Or.inr ⟨k,c,?_,r,p,cc⟩
  by_contra! hj
  linarith only [p,su,mul_lt_mul_of_pos_right hj (sub_pos.mpr hs)]

theorem Slice.upper {D s R : ℝ} (h : Slice D s R) (hs : 3/5 < s) (su : s ≤ 1) :
    D ≤ 729/128 ∨ 40*(s-3/5)*D ≤ 81*s ∨ 40*D ≤ 81*R := by
  rcases h.cases hs su with a | b | ⟨k,c,kl,r,_,nc,hc,_,v⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (by linarith only [v,r,linear_cap kl nc hc]))

theorem Slice.coarse {D s R : ℝ} (h : Slice D s R) (hs : 3/5 < s) (su : s ≤ 1) :
    Chord3 D s (21/16) := by
  obtain ⟨k,_,torus,plane,line⟩ := h.data
  refine ⟨k,torus,plane,?_⟩
  intro p
  obtain ⟨c,cz,cj,cg,cv⟩ := line p
  have j5 : 5/2 ≤ k := by
    by_contra! hh
    linarith only [p,su,mul_lt_mul_of_pos_right hh (sub_pos.mpr hs)]
  have rn : 0 ≤ 1+c-c*k := by
    linarith only [(le_div_iff₀ (show 0 < k-1 by linarith)).mp cj]
  refine ⟨c,cz,cj,pow_le_pow_left₀ (by linarith) (by linarith) 2,?_⟩
  unfold F at cv
  linarith only [pow_nonneg rn 3,mul_le_mul_of_nonneg_left cv cz]

theorem Slice.low {J D : ℝ} (lo : 17/5 ≤ J) (hi : J ≤ 11/2)
    (h : Slice D (99/100*(1-1/J)) (2*J-2)) : J*D < 71 := by
  have jp : 0 < J := by linarith
  let s := 99/100*(1-1/J)
  have sl : 3/5 < s := by unfold s; field_simp; linarith
  have su : s ≤ 81/100 := by unfold s; field_simp; linarith
  rcases h.cases sl (by linarith : s ≤ 1) with a | b | ⟨k,c,kl,r,p,nc,hc,g,v⟩
  · linarith only [mul_le_mul_of_nonneg_left a jp.le,hi]
  · have z : 40*(39*J-99)*D ≤ 81*99*(J-1) := by
      field_simp at b
      linarith only [b]
    apply (mul_lt_mul_iff_right₀ (show 0 < 39*J-99 by linarith)).mp
    linarith only [mul_le_mul_of_nonneg_left z jp.le,lo,
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  rcases le_total J (47/10) with a | a
  · have b : 40*D ≤ 81*(2*(47/10)-2) := by linarith only [linear_cap kl nc hc,r,v,a]
    linarith only [mul_le_mul_of_nonneg_left b jp.le,a]
  have k3 : 3 ≤ k := by
    change s ≤ k*(s-3/5) at p
    by_contra! q
    linarith only [p,su,mul_lt_mul_of_pos_right q (sub_pos.mpr sl)]
  exact middle a hi k3 r g hc v

end Hollow.Integral.Clipped

assert_kernel_only Hollow.Integral.Clipped.linear_cap
assert_kernel_only Hollow.Integral.Clipped.Slice.cases
assert_kernel_only Hollow.Integral.Clipped.Slice.upper
assert_kernel_only Hollow.Integral.Clipped.Slice.coarse
assert_kernel_only Hollow.Integral.Clipped.Slice.low
#print axioms Hollow.Integral.Clipped.Slice.low

namespace Hollow.Integral.Clipped

/-- Four-dimensional scalar inputs. Reflection is used at order two.
All intermediate diameters use the *same* lower bound 7/2 on plane areas. -/
structure Four (W : ℝ) : Prop where
  data : ∃ J D : ℝ,
    (J ≤ 17/5 → 2*W ≤ (17/5)^4) ∧
    (17/5 ≤ J → W ≤ J*D) ∧
    (17/5 ≤ J → ∀ s, 3/5 < s → s ≤ 99/100*(1-1/J) → Slice D s (2*J-2)) ∧
    (11 ≤ J → D ≤ 25/4 → ∃ c : ℝ, 0 ≤ c ∧ c*(J-1) ≤ 1 ∧
      (99/100)^3*(43/6) ≤ 25/4*(1+c)^3 ∧ 16*W*c ≤ 25*(1+c)^4)

theorem four {W : ℝ} (h : Four W) : W < 71 := by
  obtain ⟨J,D,torus,vol,test,line⟩ := h.data
  rcases le_total J (17/5) with h₁ | h₁
  · linarith only [torus h₁]
  have jp : 0 < J := by linarith
  let s := 99/100*(1-1/J)
  have sl : 3/5 < s := by unfold s; field_simp; linarith
  rcases le_total J (11/2) with h₂ | h₂
  · exact lt_of_le_of_lt (vol h₁) ((test h₁ s sl le_rfl).low h₁ h₂)
  have sl' : 81/100 ≤ s := by unfold s; field_simp; linarith
  rcases le_total J 11 with h₃ | h₃
  · have su : s ≤ 9/10 := by unfold s; field_simp; linarith
    have t : BandAt (21/16) s := band (by norm_num) (by norm_num) sl' su
      (by norm_num [BandAt]) (by norm_num [BandAt])
    exact band_limit (s := s) jp (vol h₁) rfl sl (by linarith) t
      ((test h₁ s sl le_rfl).coarse sl (by linarith))
  have su : 9/10 ≤ s := by unfold s; field_simp; linarith
  exact long_four h₃ ((test h₁ _ (by norm_num) su).coarse (by norm_num) (by norm_num))
    (line h₃)

theorem projected_four {Y : ℝ} (large : 75 ≤ Y) (h : Four ((99/100)^4*Y)) : False := by
  linarith only [large,four h]

end Hollow.Integral.Clipped

assert_kernel_only Hollow.Integral.Clipped.four
assert_kernel_only Hollow.Integral.Clipped.projected_four
#print axioms Hollow.Integral.Clipped.four
#print axioms Hollow.Integral.Clipped.projected_four
