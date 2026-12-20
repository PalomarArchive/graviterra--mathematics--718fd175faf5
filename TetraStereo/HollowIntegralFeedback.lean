module

public import TetraStereo.HollowIntegralFour

@[expose] public section

/-!
# A finite improvement of the rank-four covering radius

At each pass an upper bound Y for the volume in dimension four gives
a better lower bound on the covering radius. Fixed test scales suffice.
This eliminates both the two-variable convexity argument and the final
separate analysis of chord sets of 0.94 times a four-body.
-/

namespace Hollow.Integral

structure Window (Y L μ ν V : ℝ) : Prop where
  pos : 0 < L
  base : 43/6 ≤ V
  volume : Y ≤ L*V
  radius : μ ≤ ν + 1/L
  torus : ∀ T : ℝ, L ≤ T → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ μ*T → (j : ℝ)*Y ≤ T^4
  test : ∀ s : ℝ, 3/5 < s → s ≤ 1 → s ≤ ν → Chord3 (s^3*V) s (21/16)

namespace Window

variable {Y L μ ν V : ℝ} (w : Window Y L μ ν V)
include w

theorem psi {s B : ℝ} (hs : s ≤ ν) (sl : 3/5 < s) (su : s ≤ 1)
    (sg : 1 < 21/16*s) (a : 729/128 < s^3*B)
    (b : 81*s < 40*(s-3/5)*(s^3*B))
    (c : 81*(21/16*s)^3 < 120*(s^3*B)*(21/16*s-1)) : V < B :=
  (mul_lt_mul_iff_right₀ (pow_pos (show 0 < s by linarith) 3)).mp
    (three_bound (w.test s sl su hs) sl su sg a b c)

theorem ceiling : ν < 93/100 := by
  by_contra! h
  exact (w.psi (B := 43/6) h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).not_ge w.base

theorem upper {m u : ℝ} (mh : m < μ) (up : 0 < u) (gap : 93/100 + 1/u ≤ m) : L ≤ u := by
  by_contra! h
  have i := one_div_lt_one_div_of_lt up h
  linarith only [gap,mh,w.radius,w.ceiling,i]

theorem clip {l u m s B Y₀ : ℝ} (low : l ≤ L) (hi : L ≤ u) (mh : m < μ)
    (lp : 0 < l) (sh : s ≤ m-1/l) (bpos : 0 < B) (clip : u*B ≤ Y₀)
    (sl : 3/5 < s) (su : s ≤ 1) (sg : 1 < 21/16*s) (a : 729/128 < s^3*B)
    (b : 81*s < 40*(s-3/5)*(s^3*B))
    (c : 81*(21/16*s)^3 < 120*(s^3*B)*(21/16*s-1)) : Y ≤ Y₀ := by
  have hs : s ≤ ν := by
    linarith only [one_div_le_one_div_of_le lp low, w.radius, mh, sh]
  have cap := w.psi hs sl su sg a b c
  exact w.volume.trans ((mul_le_mul_of_nonneg_left cap.le w.pos.le).trans
    ((mul_le_mul_of_nonneg_right hi bpos.le).trans clip))

theorem start (m : 89/100 < μ) (l : L ≤ 64) : Y ≤ 1250 := by
  rcases le_total L 10 with h | h
  · have z := w.torus 10 h 8 (by decide) (by push_cast; linarith)
    push_cast at z
    linarith
  rcases le_total L 17 with k | k
  · apply w.clip (s := 79/100) (B := 42) h k m <;> norm_num
  apply w.clip (s := 83/100) (B := 18) k l m <;> norm_num

theorem second (m : 948/1000 < μ) (l : L ≤ 64) : Y ≤ 640 := by
  rcases le_total L 7 with h | h
  · have z := w.torus 7 h 6 (by decide) (by push_cast; linarith)
    push_cast at z
    linarith
  rcases le_total L 17 with k | k
  · apply w.clip (s := 805/1000) (B := 27) h k m <;> norm_num
  apply w.clip (s := 889/1000) (B := 10) k l m <;> norm_num

theorem third (m : 972/1000 < μ) : Y ≤ 300 := by
  have l : L ≤ 24 := w.upper m (by norm_num) (by norm_num)
  rcases le_total L 6 with h | h
  · have z := w.torus 6 h 5 (by decide) (by push_cast; linarith)
    push_cast at z
    linarith
  rcases le_total L 10 with k | k
  · apply w.clip (s := 805/1000) (B := 27) h k m <;> norm_num
  apply w.clip (s := 86/100) (B := 12) k l m <;> norm_num

theorem fourth (m : 986/1000 < μ) : Y ≤ 200 := by
  have l : L ≤ 18 := w.upper m (by norm_num) (by norm_num)
  rcases le_total L (28/5) with h | h
  · have z := w.torus (28/5) h 5 (by decide) (by push_cast; linarith)
    push_cast at z
    linarith
  rcases le_total L 7 with k | k
  · apply w.clip (s := 807/1000) (B := 26) h k m <;> norm_num
  rcases le_total L 10 with p | p
  · apply w.clip (s := 83/100) (B := 18) k p m <;> norm_num
  apply w.clip (s := 886/1000) (B := 10) p l m <;> norm_num

theorem feedback (m : 89/100 < μ) (l : L ≤ 64)
    (loss : 1-μ < 2/1000 + Y/25000) : 99/100 < μ := by
  have a := w.start m l
  have b := w.second (by linarith only [a,loss]) l
  have c := w.third (by linarith only [b,loss])
  have d := w.fourth (by linarith only [c,loss])
  linarith only [d,loss]

end Window

end Hollow.Integral

assert_kernel_only Hollow.Integral.Window.psi
assert_kernel_only Hollow.Integral.Window.ceiling
assert_kernel_only Hollow.Integral.Window.upper
assert_kernel_only Hollow.Integral.Window.clip
assert_kernel_only Hollow.Integral.Window.start
assert_kernel_only Hollow.Integral.Window.second
assert_kernel_only Hollow.Integral.Window.third
assert_kernel_only Hollow.Integral.Window.fourth
assert_kernel_only Hollow.Integral.Window.feedback
#print axioms Hollow.Integral.Window.feedback
