module

public import TetraStereo.HollowClipped

@[expose] public section

/-! # Four-dimensional feedback from the clipped support integral

Only the order-two torus argument is needed for all rows of this
finite descent. The variable μ is any guaranteed scale of a hollow
translate. No closedness of the set of such scales is required. -/

namespace Hollow.Integral.Clipped

structure Window (Y x μ : ℝ) : Prop where
  pos : 0 < x
  loss : 998/1000 - Y/25000 ≤ μ
  start : 84/100 ≤ μ
  cap : x ≤ 64
  ceiling : μ - 1/x < 93/100
  reflect : ∀ a : ℝ, x ≤ a → 2 ≤ 84/100*a → 2*Y ≤ a^4
  test : ∀ m : ℝ, 84/100 ≤ m → m ≤ μ → 17/5 ≤ m*x →
    ∀ s : ℝ, 3/5 < s → s ≤ m-1/x →
      ∃ D : ℝ, m^3*Y ≤ x*D ∧ Slice D s (2*m*x-2)

namespace Window

variable {Y x μ : ℝ} (w : Window Y x μ)
include w

theorem clip {l u m s B Z : ℝ} (low : l ≤ x) (hi : x ≤ u)
    (mh : m ≤ μ) (ml : 84/100 ≤ m)
    (lp : 0 < l) (gate : 17/5 ≤ m*l) (sh : s ≤ m-1/l)
    (sl : 3/5 < s) (su : s ≤ 1) (a : 729/128 < B)
    (b : 81*s < 40*(s-3/5)*B) (bound : u*B ≤ m^3*Z)
    (either : 81*(2*m*u-2) < 40*B ∨
      (1 < 21/16*s ∧ 81*(21/16*s)^3 < 120*B*(21/16*s-1))) :
    Y < Z := by
  have mp : 0 < m := by linarith
  obtain ⟨D,v,e⟩ := w.test m ml mh (gate.trans (mul_le_mul_of_nonneg_left low mp.le))
    s sl (by linarith only [sh,one_div_le_one_div_of_le lp low])
  have db : D < B := by
    rcases either with l | ⟨sg,c⟩
    · rcases e.upper sl su with h | h | h
      · exact h.trans_lt a
      · exact (mul_lt_mul_iff_right₀ (show 0 < 40*(s-3/5) by linarith)).mp (h.trans_lt b)
      linarith only [h,l,mul_le_mul_of_nonneg_left hi mp.le]
    exact three_bound (e.coarse sl su) sl su sg a b c
  apply (mul_lt_mul_iff_right₀ (pow_pos mp 3)).mp
  linarith only [v,bound,mul_lt_mul_of_pos_left db w.pos,
    mul_le_mul_of_nonneg_right hi (show 0 ≤ B by linarith only [a])]

theorem first : Y < 1350 := by
  rcases le_total x 5 with h | h
  · linarith only [w.reflect 5 h (by norm_num)]
  rcases le_total x 15 with k | k
  · apply w.clip (s := 64/100) (B := 47) h k w.start <;> norm_num
  rcases le_total x 17 with p | p
  · apply w.clip (s := 84/100-1/15) (B := 4706/100) k p w.start <;> norm_num
  rcases le_total x 27 with q | q
  · apply w.clip (s := 84/100-1/17) (B := 29) p q w.start <;> norm_num
  rcases le_total x 54 with r | r
  · apply w.clip (s := 84/100-1/27) (B := 147/10) q r w.start <;> norm_num
  apply w.clip (s := 84/100-1/54) (B := 11) r w.cap w.start <;> norm_num

theorem second : Y < 450 := by
  have m : 944/1000 ≤ μ := by linarith only [w.first,w.loss]
  rcases le_total x 5 with h | h
  · linarith only [w.reflect 5 h (by norm_num)]
  rcases le_total x 10 with k | k
  · apply w.clip (s := 744/1000) (B := 35) h k m <;> norm_num
  rcases le_total x 44 with p | p
  · apply w.clip (s := 844/1000) (B := 86/10) k p m <;> norm_num
  apply w.clip (s := 944/1000-1/44) (B := 59/10) p w.cap m <;> norm_num

theorem third : Y < 200 := by
  have m : 98/100 ≤ μ := by linarith only [w.second,w.loss]
  have u : x ≤ 20 := by
    by_contra! h
    linarith only [m,w.ceiling,one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<20) h]
  rcases le_total x (17/4) with h | h
  · linarith only [w.reflect (17/4) h (by norm_num)]
  rcases le_total x 7 with k | k
  · apply w.clip (s := 74/100) (B := 24) h k m <;> norm_num
  apply w.clip (s := 98/100-1/7) (B := 92/10) k u m <;> norm_num

theorem feedback : 99/100 < μ := by
  linarith only [w.third,w.loss]

theorem impossible (large : 75 ≤ Y)
    (test : 99/100 < μ → Four ((99/100)^4*Y)) : False :=
  projected_four large (test w.feedback)

end Window
end Hollow.Integral.Clipped

assert_kernel_only Hollow.Integral.Clipped.Window.clip
assert_kernel_only Hollow.Integral.Clipped.Window.first
assert_kernel_only Hollow.Integral.Clipped.Window.second
assert_kernel_only Hollow.Integral.Clipped.Window.third
assert_kernel_only Hollow.Integral.Clipped.Window.feedback
assert_kernel_only Hollow.Integral.Clipped.Window.impossible
#print axioms Hollow.Integral.Clipped.Window.impossible
