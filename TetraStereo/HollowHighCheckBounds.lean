module

public import TetraStereo.HollowDescentConclusion

@[expose] public section

/-!
# A single wide-fibre exclusion for every quotient of rank at least two

D is the maximum of the Sylvester product and the normalized volume
of the quotient. Thus D ≥ 6 even when the quotient has volume three.
The contradiction uses only a planar projection and ordinary diameter.
-/

namespace Hollow.HighCheck

theorem exclude {D L V B : ℝ} (h : 6 ≤ D)
    (lp : 0 < L) (bn : 0 ≤ B)
    (large : 11*D^2 ≤ V) (cube : D^3 ≤ 2*V)
    (area : (D+1)^2 ≤ 2*D*B) (diam : V ≤ L^3) (cyl : V ≤ L*B)
    (plane : ∀ s : ℝ, 0 < s → s ≤ 1-1/(8*D)-1/L →
      1 < (1+2/D)*s → (1+2/D)*s ≤ 2 →
      2*((1+2/D)*s-1)*B ≤ (1+2/D)^2) : False := by
  have dp : 0 < D := by linarith
  have ll : 79/100*D < L := by
    by_contra! e
    linarith only [cube,diam,pow_le_pow_left₀ lp.le e 3,pow_pos dp 3]
  let w := 1+2/D
  let s := 1-1/(8*D)-1/L
  let δ := (w*s-1)*D
  have wp : 0 < w := by unfold w; positivity
  have wu : w ≤ 4/3 := by unfold w; field_simp; linarith
  have su : s ≤ 1 := by
    unfold s
    linarith only [div_pos zero_lt_one lp,div_pos zero_lt_one (by positivity : 0 < 8*D)]
  have eq : δ*L = (15/8-1/(4*D))*L-(D+2) := by
    unfold δ w s
    field_simp
    ring
  have lt : 11/6*L - 4/3*D ≤ δ*L := by
    have t : 11/6 ≤ 15/8-1/(4*D) := by field_simp; linarith
    linarith only [eq,h,mul_le_mul_of_nonneg_right t lp.le]
  have low : 1/8 < δ := by
    apply (mul_lt_mul_iff_left₀ lp).mp
    linarith only [lt,ll,dp]
  have dg : 1 < w*s := by
    apply (mul_lt_mul_iff_left₀ dp).mp
    unfold δ at low
    linarith only [low]
  have sp : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans dg) wp.le
  have hi : w*s ≤ 2 := by
    linarith only [wu,mul_le_mul_of_nonneg_left su wp.le]
  have pl : 2*(w*s-1)*B ≤ w^2 := plane s sp le_rfl dg hi
  have cap : 2*δ*B ≤ w^2*D := by
    unfold δ
    linarith only [mul_le_mul_of_nonneg_right pl dp.le]
  have du : δ ≤ 64/49 := by
    have p : 0 < δ := by linarith
    have x : δ*(D+1)^2 ≤ (D+2)^2 := by
      have e : w^2*D^2 = (D+2)^2 := by unfold w; field_simp
      linarith only [e,mul_le_mul_of_nonneg_left area p.le,mul_le_mul_of_nonneg_right cap dp.le]
    have q : D+2 ≤ 8/7*(D+1) := by linarith
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (D+1)^2)).mp
    linarith only [x,pow_le_pow_left₀ (by positivity) q 2]
  have lu : L ≤ 3*D := by
    linarith only [lt,mul_le_mul_of_nonneg_right du lp.le,dp]
  have c : 2*δ*B ≤ 16/9*D := by
    linarith only [cap,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wp.le wu 2) dp.le]
  rcases le_total L (3/2*D) with e|e
  · have a : B ≤ 64/9*D := by linarith only [c,mul_le_mul_of_nonneg_right low.le bn]
    linarith only [large,cyl,mul_le_mul_of_nonneg_right e bn,
      mul_le_mul_of_nonneg_left a dp.le,sq_pos_of_pos dp]
  have m : 1/2 ≤ δ := by
    apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [lt,e,dp]
  have a : B ≤ 16/9*D := by linarith only [c,mul_le_mul_of_nonneg_right m bn]
  linarith only [large,cyl,mul_le_mul_of_nonneg_right lu bn,
    mul_le_mul_of_nonneg_left a dp.le,sq_pos_of_pos dp]

end Hollow.HighCheck
assert_kernel_only Hollow.HighCheck.exclude
#print axioms Hollow.HighCheck.exclude
