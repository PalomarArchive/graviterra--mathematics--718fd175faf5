module

public import TetraStereo.HollowIntegral

@[expose] public section

/-!
# Three passes using only ordinary volume and homothetic images

The two tests R and P in FULL.md use respectively the untruncated
diameter estimate and the positive-slope bound at rank three.
No covering radius, multiple-packing bound or rank-four moment estimates
enter this argument. The hypotheses on cap volumes remain geometric inputs.
-/

namespace Hollow.Integral.Descent

/-- W is the volume of a hollow 3-body of longest chord j containing a
translate of s times the rank-three image. Keeping j explicit permits
a comparison to the preceding chord. -/
structure Three (W s j : ℝ) : Prop where
  reflect : j ≤ 9/4 → 2*W ≤ (9/4)^3
  plane : 9/4 ≤ j → j*(s-3/5) ≤ s →
    2*((3*s-1)*j-3*s)*W ≤ (3*s)^2*(j-1)^2 ∨
    6*((3*s-1)*j-3*s)*W ≤ (3*s)^2*j^2
  flat : 9/4 ≤ j → s ≤ j*(s-3/5) → 40*W ≤ 81*j
  line : s ≤ j*(s-3/5) → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(j-1) ∧
    (21/16*s)^2 ≤ (1+c)^2 ∧ 120*W*c ≤ 81*(1+c)^3

theorem Three.toChord3 {W s j : ℝ} (h : Three W s j) : Chord3 W s (21/16) :=
  ⟨j,h.reflect,h.plane,h.line⟩

theorem Three.by_length {W s j B : ℝ} (h : Three W s j)
    (hs : 3/5 < s) (su : s ≤ 1)
    (a : 729/128 < B) (b : 81*s < 40*(s-3/5)*B) (c : 81*j < 40*B) : W < B := by
  rcases le_total j (9/4) with l | l
  · linarith only [h.reflect l,a]
  rcases le_total (j*(s-3/5)) s with p | p
  · exact (mul_lt_mul_iff_right₀ (show 0 < 40*(s-3/5) by linarith)).mp
      (lt_of_le_of_lt (short_chord hs su l p (h.plane l p)) b)
  linarith only [h.flat l p,c]

/-- Y and L are the rank-four volume and diameter. V and J are the
corresponding quantities at rank three. A translate is hollow at scale t
in rank four. The test field is at scales in rank three obtained by projection. -/
structure Window (Y L V J t : ℝ) : Prop where
  pos : 0 < L
  base : 43/6 ≤ V
  volume : Y ≤ L*V
  diameter : Y ≤ L^4
  length : J ≤ 2*L
  test : ∀ s : ℝ, 3/5 < s → s ≤ 1 → s ≤ t-1/L → ∃ j, j ≤ s*J ∧ Three (s^3*V) s j

namespace Window

variable {Y L V J t : ℝ} (w : Window Y L V J t)
include w

theorem ceiling : t-1/L < 93/100 := by
  by_contra! e
  obtain ⟨_,_,test⟩ := w.test _ (by norm_num) (by norm_num) e
  have z := test.toChord3
  have q := three_bound (B := (93/100)^3*(43/6)) z (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [q,w.base]

theorem small {a Z : ℝ} (lo : L ≤ a) (cap : a^4 < Z) : Y < Z :=
  (w.diameter.trans (pow_le_pow_left₀ w.pos.le lo 4)).trans_lt cap

theorem bound {s b B Z : ℝ} (hi : L ≤ b) (pos : 0 < s)
    (bp : 0 < B) (cap : b*B < Z) (v : s^3*V < s^3*B) : Y < Z := by
  have z := (mul_lt_mul_iff_right₀ (pow_pos pos 3)).mp v
  exact w.volume.trans_lt ((mul_lt_mul_of_pos_left z w.pos).trans
    ((mul_le_mul_of_nonneg_right hi bp.le).trans_lt cap))

theorem testR {m a b s B Z : ℝ} (hm : m < t) (lo : a ≤ L) (hi : L ≤ b)
    (ap : 0 < a) (sl : 3/5 < s) (su : s ≤ 1) (sh : s ≤ m-1/a)
    (bp : 0 < B) (cap : b*B < Z) (u : 729/128 < s^3*B)
    (v : 81*s < 40*(s-3/5)*(s^3*B)) (r : 162*s*b < 40*(s^3*B)) : Y < Z := by
  have hs : s ≤ t-1/L := by linarith only [hm,sh,one_div_le_one_div_of_le ap lo]
  have sp : 0 < s := by linarith only [sl]
  apply w.bound hi sp bp cap
  obtain ⟨j,hj,tj⟩ := w.test s sl su hs
  apply tj.by_length sl su u v
  have x : J ≤ 2*b := by linarith only [w.length,hi]
  linarith only [r,hj,mul_le_mul_of_nonneg_left x sp.le]

theorem testP {m a b s B Z : ℝ} (hm : m < t) (lo : a ≤ L) (hi : L ≤ b)
    (ap : 0 < a) (sl : 3/5 < s) (su : s ≤ 1) (sh : s ≤ m-1/a)
    (bp : 0 < B) (cap : b*B < Z) (u : 729/128 < s^3*B)
    (v : 81*s < 40*(s-3/5)*(s^3*B)) (sg : 1 < 21/16*s)
    (r : 81*(21/16*s)^3 < 120*(s^3*B)*(21/16*s-1)) : Y < Z := by
  have hs : s ≤ t-1/L := by linarith only [hm,sh,one_div_le_one_div_of_le ap lo]
  obtain ⟨_,_,test⟩ := w.test s sl su hs
  exact w.bound hi (by linarith only [sl] : 0 < s) bp cap
    (three_bound test.toChord3 sl su sg u v r)

theorem first (m : 843/1000 < t) (x : L ≤ 64) : Y < 1800 := by
  rcases le_total L (13/2) with h | h
  · exact w.small h (by norm_num)
  rcases le_total L 14 with i | i
  · apply w.testR (s := 689/1000) (B := 120) m h i <;> norm_num
  rcases le_total L 16 with j | j
  · apply w.testR (s := 771/1000) (B := 110) m i j <;> norm_num
  rcases le_total L 27 with k | k
  · apply w.testP (s := 780/1000) (B := 65) m j k <;> norm_num
  apply w.testP (s := 805/1000) (B := 27) m k x <;> norm_num

theorem second (m : 929/1000 < t) (x : L ≤ 64) : Y < 555 := by
  rcases le_total L (24/5) with h | h
  · exact w.small h (by norm_num)
  rcases le_total L 8 with i | i
  · apply w.testR (s := 720/1000) (B := 63) m h i <;> norm_num
  rcases le_total L 18 with j | j
  · apply w.testP (s := 804/1000) (B := 28) m i j <;> norm_num
  rcases le_total L 42 with k | k
  · apply w.testP (s := 873/1000) (B := 11) m j k <;> norm_num
  apply w.testP (s := 905/1000) (B := 17/2) m k x <;> norm_num

theorem third (m : 977/1000 < t) : Y < 220 := by
  have x : L ≤ 22 := by
    by_contra! e
    linarith only [m,w.ceiling,one_div_lt_one_div_of_lt (by norm_num) e]
  rcases le_total L (77/20) with h | h
  · exact w.small h (by norm_num)
  rcases le_total L (26/5) with i | i
  · apply w.testR (s := 717/1000) (B := 41) m h i <;> norm_num
  rcases le_total L (57/10) with j | j
  · apply w.testR (s := 784/1000) (B := 38) m i j <;> norm_num
  rcases le_total L (71/10) with k | k
  · apply w.testP (s := 801/1000) (B := 30) m j k <;> norm_num
  rcases le_total L 13 with l | l
  · apply w.testP (s := 836/1000) (B := 16) m k l <;> norm_num
  apply w.testP (s := 900/1000) (B := 9) m l x <;> norm_num

theorem feedback (m : 843/1000 < t) (x : L ≤ 64)
    (loss : 9986/10000-Y/26000 < t) : 99/100 < t := by
  have a := w.first m x
  have b := w.second (by linarith only [a,loss]) x
  have c := w.third (by linarith only [b,loss])
  linarith only [c,loss]

end Window

end Hollow.Integral.Descent
assert_kernel_only Hollow.Integral.Descent.Three.toChord3
#print axioms Hollow.Integral.Descent.Three.toChord3
assert_kernel_only Hollow.Integral.Descent.Three.by_length
#print axioms Hollow.Integral.Descent.Three.by_length
assert_kernel_only Hollow.Integral.Descent.Window.ceiling
#print axioms Hollow.Integral.Descent.Window.ceiling
assert_kernel_only Hollow.Integral.Descent.Window.small
#print axioms Hollow.Integral.Descent.Window.small
assert_kernel_only Hollow.Integral.Descent.Window.bound
#print axioms Hollow.Integral.Descent.Window.bound
assert_kernel_only Hollow.Integral.Descent.Window.testR
#print axioms Hollow.Integral.Descent.Window.testR
assert_kernel_only Hollow.Integral.Descent.Window.testP
#print axioms Hollow.Integral.Descent.Window.testP
assert_kernel_only Hollow.Integral.Descent.Window.first
#print axioms Hollow.Integral.Descent.Window.first
assert_kernel_only Hollow.Integral.Descent.Window.second
#print axioms Hollow.Integral.Descent.Window.second
assert_kernel_only Hollow.Integral.Descent.Window.third
#print axioms Hollow.Integral.Descent.Window.third
assert_kernel_only Hollow.Integral.Descent.Window.feedback
#print axioms Hollow.Integral.Descent.Window.feedback
