module

public import TetraStereo.HollowIntegralMoment
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Rank-four hollow estimate

A form for a hollow W containing the relevant scaled images. The same
estimate treats a hollow top body directly and a hollow translate of
0.99 times an intermediate body. The inputs are lower-dimensional chord
and moment estimates. LTTZ Proposition 5.5 is not an input.
-/

namespace Hollow.Integral

def BandAt (g s : ℝ) : Prop := 1 < g*s ∧ 729/128 < 71*(1-100*s/99) ∧
  81*s < 40*(s-3/5)*(71*(1-100*s/99)) ∧
  81*(g*s)^3 < 120*(71*(1-100*s/99))*(g*s-1)

/-- A direct cubic certificate replaces a convexity argument. -/
theorem band {a b s g : ℝ} (ap : 0 < a) (gp : 0 < g)
    (lo : a ≤ s) (hi : s ≤ b) (l : BandAt g a) (r : BandAt g b) : BandAt g s := by
  rcases eq_or_lt_of_le lo with e | lt
  · rwa [← e]
  obtain ⟨hl,pl,ql,zl⟩ := l
  obtain ⟨_,pr,qr,zr⟩ := r
  have gap := sub_pos.mpr (lt.trans_le hi)
  have left := sub_pos.mpr lt
  have right := sub_nonneg.mpr hi
  have sec := mul_nonneg (mul_nonneg left.le right) gap.le
  refine ⟨hl.trans (mul_lt_mul_of_pos_left lt gp),by linarith only [hi,pr],?_,?_⟩
  · apply (mul_lt_mul_iff_right₀ gap).mp
    linarith only [mul_le_mul_of_nonneg_left ql.le right, mul_lt_mul_of_pos_left qr left,sec]
  · apply (mul_lt_mul_iff_right₀ gap).mp
    linarith only [mul_le_mul_of_nonneg_left zl.le right, mul_lt_mul_of_pos_left zr left,
      mul_nonneg sec gp.le, mul_nonneg sec
        (mul_nonneg (pow_nonneg gp.le 3) (show 0 ≤ a+b+s by linarith))]

theorem band_limit {W D L g s : ℝ} (lp : 0 < L) (vol : W ≤ L*D)
    (sc : s = 99/100*(1-1/L)) (sl : 3/5 < s) (su : s ≤ 1)
    (t : BandAt g s) (h : Chord3 D s g) : W < 71 := by
  have c := three_bound h sl su t.1 t.2.1 t.2.2.1 t.2.2.2
  have eq : L * (71*(1-100*s/99)) = 71 := by
    rw [sc]
    field_simp
    ring
  exact lt_of_lt_of_eq (lt_of_le_of_lt vol (mul_lt_mul_of_pos_left c lp)) eq

/-- For chords of length at least eleven the upper bound c ≤ 1/10
suffices. No monotonicity of (1+c)^4/c is needed. -/
theorem long_four {L W D : ℝ} (ll : 11 ≤ L) (h : Chord3 D (9/10) (21/16))
    (line : D ≤ 25/4 → ∃ c : ℝ, 0 ≤ c ∧ c*(L-1) ≤ 1 ∧
      (99/100)^3*(43/6) ≤ 25/4*(1+c)^3 ∧ 16*W*c ≤ 25*(1+c)^4) :
    W < 71 := by
  have d : D < 25/4 := three_bound h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c,cz,ch,ratio,v⟩ := line d.le
  have cl : 1/30 < c := by
    by_contra! e
    linarith only [ratio,pow_le_pow_left₀ (show 0 ≤ 1+c by linarith)
      (show 1+c ≤ 31/30 by linarith) 3]
  have cu : c ≤ 1/10 := by linarith only [ch,mul_le_mul_of_nonneg_left ll cz]
  apply (mul_lt_mul_iff_left₀ (show 0 < c by linarith)).mp
  linarith only [cl,v,pow_le_pow_left₀ (show 0 ≤ 1+c by linarith)
    (show 1+c ≤ 11/10 by linarith) 4]

/-- L is the rational diameter and D the volume of its unit chord set.
For short diameters we use LTTZ Lemma 3.3.
At intermediate diameters a small planar projection gives PlanarMoment,
otherwise all planar images have the stronger lower bound 4 before scaling.
The last field is the supporting-line estimate (3.3) at A=25/4. -/
structure Chord4 (W : ℝ) : Prop where
  data : ∃ L D : ℝ,
    (L ≤ 41/10 → 4*W ≤ (41/10)^4) ∧
    (41/10 ≤ L → W ≤ L*D) ∧
    (41/10 ≤ L → L ≤ 11/2 → PlanarMoment (W/(121/20)) ∨
      Chord3 D (99/100*(1-1/L)) (7/5)) ∧
    (11/2 ≤ L → ∀ s, 3/5 < s → s ≤ 99/100*(1-1/L) → Chord3 D s (21/16)) ∧
    (11 ≤ L → D ≤ 25/4 → ∃ c : ℝ, 0 ≤ c ∧ c*(L-1) ≤ 1 ∧
      (99/100)^3*(43/6) ≤ 25/4*(1+c)^3 ∧ 16*W*c ≤ 25*(1+c)^4)

theorem hollow_four {W : ℝ} (h : Chord4 W) : W < 71 := by
  obtain ⟨L,D,torus,vol,medium,high,line⟩ := h.data
  rcases le_total L (41/10) with h₁ | h₁
  · linarith only [torus h₁]
  have lp : 0 < L := by linarith
  let s := 99/100*(1-1/L)
  have sl : 3069/4100 ≤ s := by unfold s; field_simp; linarith
  rcases le_total L (11/2) with h₂ | h₂
  · have su : s ≤ 81/100 := by unfold s; field_simp; linarith
    rcases medium h₁ h₂ with small | big
    · exact small_image small
    have t : BandAt (7/5) s := band (by norm_num) (by norm_num) sl su
      (by norm_num [BandAt]) (by norm_num [BandAt])
    exact band_limit (s := s) lp (vol h₁) rfl (by linarith : 3/5 < s) (by linarith) t big
  have sl' : 81/100 ≤ s := by unfold s; field_simp; linarith
  rcases le_total L 11 with h₃ | h₃
  · have su : s ≤ 9/10 := by unfold s; field_simp; linarith
    have t : BandAt (21/16) s := band (by norm_num) (by norm_num) sl' su
      (by norm_num [BandAt]) (by norm_num [BandAt])
    exact band_limit (s := s) lp (vol h₁) rfl (by linarith : 3/5 < s) (by linarith) t
      (high h₂ s (by linarith) le_rfl)
  have su : 9/10 ≤ s := by unfold s; field_simp; linarith
  exact long_four h₃ (high h₂ _ (by norm_num) su) (line h₃)

/-- At the top no preliminary dilation beyond the body is necessary. -/
theorem rank_four {V : ℝ} (h : Chord4 V) : V < 147/2 := by
  linarith only [hollow_four h]

/-- The projection threshold admits a stronger conclusion than 74. -/
theorem projection_four {V μ : ℝ} (h : 99/100 < μ → Chord4 ((99/100)^4*V))
    (large : 74 ≤ V) : μ ≤ 99/100 := by
  by_contra! e
  linarith only [large,hollow_four (h e)]

end Hollow.Integral

assert_kernel_only Hollow.Integral.band
assert_kernel_only Hollow.Integral.band_limit
assert_kernel_only Hollow.Integral.long_four
assert_kernel_only Hollow.Integral.hollow_four
assert_kernel_only Hollow.Integral.rank_four
assert_kernel_only Hollow.Integral.projection_four
#print axioms Hollow.Integral.hollow_four
#print axioms Hollow.Integral.rank_four
#print axioms Hollow.Integral.projection_four
