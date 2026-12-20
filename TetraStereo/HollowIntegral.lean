module

public import TetraStereo.KernelOnly
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Integral wide projections

Numerical implications over real volumes and covering radii. The geometric
estimates entering at each stage are explicit. No convex-body theorem is
postulated as an axiom. In particular the rank-three estimates below are
derived without taking LTTZ Lemma 5.1 as a premise.
-/

namespace Hollow.Integral

/-- A secant bound for the supporting-line estimate of LTTZ (3.3). -/
theorem cubic_secant {r c B : ℝ} (hr : 0 < r) (lo : r ≤ c) (hi : c ≤ 2/3)
    (left : 81 * (1+r)^3 < 120 * B * r) (base : 729/128 ≤ B) :
    81 * (1+c)^3 < 120 * B * c := by
  rcases eq_or_lt_of_le lo with eq | lt
  · rwa [← eq]
  have endpoint : 81 * (1+(2:ℝ)/3)^3 < 120 * B * (2/3) := by linarith
  have gap : 0 < 2/3-r := by linarith
  have prod := mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
    (show 0 ≤ 3+r+c+2/3 by linarith)
  apply (mul_lt_mul_iff_right₀ gap).mp
  linarith only [mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr hi),
    mul_lt_mul_of_pos_left endpoint (sub_pos.mpr lt), mul_nonneg prod gap.le]

/-- The two terms in (3.4) in the range before the width reaches 9/5.
The second polynomial has a positive remainder above its endpoint chord. -/
theorem short_chord {s j V : ℝ} (hs : 3/5 < s) (su : s ≤ 1) (hj : 9/4 ≤ j)
    (low : j*(s-3/5) ≤ s)
    (plane : 2*((3*s-1)*j-3*s)*V ≤ (3*s)^2*(j-1)^2 ∨
      6*((3*s-1)*j-3*s)*V ≤ (3*s)^2*j^2) :
    40*(s-3/5)*V ≤ 81*s := by
  have hp : 0 < (3*s-1)*j-3*s := by
    linarith only [hs, mul_nonneg (show 0 ≤ 3*s-1 by linarith) (sub_nonneg.mpr hj)]
  have sp : 0 < s := by linarith
  have kl : 0 ≤ s - j*(s-3/5) := sub_nonneg.mpr low
  have jm : 0 ≤ j-9/4 := sub_nonneg.mpr hj
  apply (mul_le_mul_iff_right₀ hp).mp
  rcases plane with p | p
  · have q : 0 ≤ 4*j*s - 4*s - 3 := by linarith only [hs, mul_nonneg jm sp.le]
    linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hs.le),
      mul_nonneg (mul_nonneg sp.le kl) q]
  · have q : 0 ≤ -65*s^2+108*s-27 := by
      linarith only [hs, mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr su)]
    linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hs.le),
      mul_nonneg (mul_nonneg (sq_nonneg s) kl) jm, mul_nonneg sp.le (mul_nonneg jm q),
      mul_nonneg sp.le (mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr su))]

/-- Scalar inputs from (3.4) and planar area at widths 3s(1-1/j)
and 9/5, then from (3.3) with level area bounded by 81/40.
The last premise uses the planar image lower bound (81/40)g².
Here j is the diameter of a hollow 3-body of volume V containing sQ. -/
structure Chord3 (V s g : ℝ) : Prop where
  data : ∃ j : ℝ,
    (j ≤ 9/4 → 2*V ≤ (9/4)^3) ∧
    (9/4 ≤ j → j*(s-3/5) ≤ s →
      2*((3*s-1)*j-3*s)*V ≤ (3*s)^2*(j-1)^2 ∨
      6*((3*s-1)*j-3*s)*V ≤ (3*s)^2*j^2) ∧
    (s ≤ j*(s-3/5) → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(j-1) ∧
      (g*s)^2 ≤ (1+c)^2 ∧ 120*V*c ≤ 81*(1+c)^3)

theorem three_bound {V s g B : ℝ} (h : Chord3 V s g) (hs : 3/5 < s)
    (su : s ≤ 1) (hg : 1 < g*s) (b₁ : 729/128 < B) (b₂ : 81*s < 40*(s-3/5)*B)
    (b₃ : 81*(g*s)^3 < 120 * B * (g*s-1)) : V < B := by
  obtain ⟨j,torus,plane,line⟩ := h.data
  rcases le_total j (9/4) with l | l
  · linarith only [torus l,b₁]
  rcases le_total (j*(s-3/5)) s with p | p
  · exact (mul_lt_mul_iff_right₀ (show 0 < 40*(s-3/5) by linarith)).mp
      (lt_of_le_of_lt (short_chord hs su l p (plane l p)) b₂)
  obtain ⟨c,cz,cj,cg,cv⟩ := line p
  have j5 : 5/2 ≤ j := by
    by_contra! hh
    linarith only [p,su,mul_lt_mul_of_pos_right hh (sub_pos.mpr hs)]
  have c2 : c ≤ 2/3 := cj.trans ((div_le_iff₀ (show 0 < j-1 by linarith)).mpr (by linarith))
  have cl : g*s-1 ≤ c := by
    by_contra! he
    linarith only [cg, mul_pos (show 0 < g*s-(1+c) by linarith)
      (show 0 < g*s+(1+c) by linarith)]
  have z := cubic_secant (sub_pos.mpr hg) cl c2 (B := B) (by linarith only [b₃]) b₁.le
  apply (mul_lt_mul_iff_left₀ (show 0 < c by linarith)).mp
  linarith only [cv,z]

theorem rank_three (V : ℝ) (h : Chord3 V 1 (21/16)) : V < 6 :=
  three_bound h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Hollow.Integral

assert_kernel_only Hollow.Integral.cubic_secant
assert_kernel_only Hollow.Integral.short_chord
assert_kernel_only Hollow.Integral.three_bound
assert_kernel_only Hollow.Integral.rank_three
#print axioms Hollow.Integral.rank_three
