module

public import TetraStereo.HollowClippedFeedback
public import TetraStereo.HollowIntegralTail

@[expose] public section

/-! # Descent using only diameter in ranks five and higher

The earlier tail estimates are reproved without the order-eleven torus
input. The crucial difference is the threshold 0.84 in place of 0.89
for the rank-four scale. Here μ is a lower bound for an available scale,
which may simply be tracked by subtraction at each projection. -/

namespace Hollow.Integral.Clipped

structure Tail (d : ℕ) (V J μ : ℕ → ℝ) : Prop where
  hollow : 1 ≤ μ d
  large : ∀ i, 5 ≤ i → i ≤ d → (f 1 (i-1) : ℝ)^2 ≤ (i.factorial : ℝ)*V i
  pos : ∀ i, 5 ≤ i → i ≤ d → 0 < J i
  diameter : ∀ i, 5 ≤ i → i ≤ d → V i ≤ J i ^ i
  drop : ∀ i, 5 ≤ i → i ≤ d → μ i ≤ μ (i-1) + 1/J i
  length : ∀ i, 5 ≤ i → i ≤ d → J (i-1) ≤ 2*J i
  volume : ∀ i, 5 ≤ i → i ≤ d → V i ≤ J i * V (i-1)

namespace Tail

variable {d : ℕ} {V J μ : ℕ → ℝ} (h : Tail d V J μ)
include h

theorem tail_chord (n : ℕ) (le : n+7 ≤ d) : (scale n : ℝ) ≤ J (n+7) := by
  have q : ((n+7).factorial : ℝ) * (scale n : ℝ)^(n+7) ≤ (f 1 (n+6) : ℝ)^2 := by
    exact_mod_cast tail_size n
  have v := h.large (n+7) (by omega) le
  rw [show n+7-1=n+6 by omega] at v
  have p : (0:ℝ) < (n+7).factorial := by exact_mod_cast Nat.factorial_pos _
  have z := ((mul_le_mul_iff_right₀ p).mp (q.trans v)).trans
    (h.diameter (n+7) (by omega) le)
  by_contra! e
  exact z.not_gt (pow_lt_pow_left₀ e (h.pos _ (by omega) le).le (by omega))

theorem tail_loss (n : ℕ) (le : n+6 ≤ d) : 1-μ (n+6) < 2/(scale n : ℝ) := by
  have p : 0 < scale n := by unfold scale; positivity
  have pr : (0:ℝ) < scale n := by exact_mod_cast p
  rcases eq_or_lt_of_le le with e | l
  · rw [e]
    exact lt_of_le_of_lt (sub_nonpos.mpr h.hollow) (by positivity)
  have b := tail_loss (n+1) (by omega)
  rw [show n+1+6=n+7 by omega,scale_next,Nat.cast_mul,Nat.cast_ofNat,
    show 2/(2*(scale n : ℝ)) = 1/(scale n : ℝ) by field_simp] at b
  have a := h.drop (n+7) (by omega) (by omega)
  rw [show n+7-1=n+6 by omega] at a
  have c := one_div_le_one_div_of_le pr (h.tail_chord n (by omega))
  rw [show 2/(scale n : ℝ) = 2*(1/(scale n : ℝ)) by ring]
  linarith only [a,b,c]
termination_by d-(n+6)
decreasing_by omega

theorem size_five (le : 5 ≤ d) : 27000 < V 5 := by
  have v := h.large 5 le_rfl le
  norm_num [f,Nat.factorial] at v
  linarith only [v]

theorem size_six (le : 6 ≤ d) : 14000000000 < V 6 := by
  have v := h.large 6 (by decide) le
  norm_num [f,Nat.factorial] at v
  linarith only [v]

theorem mu_five (le : 5 ≤ d) : 977/1000 < μ 5 := by
  rcases eq_or_lt_of_le le with e | l
  · rw [e]; linarith only [h.hollow]
  have v := (h.size_six l).trans_le (h.diameter 6 (by decide) l)
  have j : 48 < J 6 := by
    by_contra! e
    linarith only [v,pow_le_pow_left₀ (h.pos 6 (by decide) l).le e 6]
  have a := h.tail_loss 0 l
  norm_num [scale] at a
  have b : μ 6 ≤ μ 5 + 1/J 6 := h.drop 6 (by decide) l
  linarith only [a,b,one_div_lt_one_div_of_lt (by norm_num) j]

theorem loss_six (le : 6 ≤ d) (large : 75 < V 4) : 1 / J 6 < V 4 / 500000 := by
  have a : V 5 ≤ J 5 * V 4 := h.volume 5 le_rfl (by omega)
  have b : V 6 ≤ J 6 * V 5 := h.volume 6 (by decide) le
  have l : J 5 ≤ 2*J 6 := h.length 6 (by decide) le
  have p := h.pos 6 (by decide) le
  have y : 0 < V 4 := by linarith
  have vol : 7000000000 < (J 6)^2 * V 4 := by
    linarith only [h.size_six le,b,mul_le_mul_of_nonneg_left a p.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l y.le) p.le]
  rw [div_lt_div_iff₀ p (by norm_num)]
  by_contra! e
  linarith only [mul_lt_mul_of_pos_right vol y,large,
    pow_le_pow_left₀ (mul_nonneg y.le p.le) e 2]

theorem loss_four (le : 5 ≤ d) (large : 75 < V 4) :
    1-μ 4 < 2/1000 + V 4/25000 := by
  have p := h.pos 5 le_rfl le
  have v : V 5 ≤ J 5 * V 4 := h.volume 5 le_rfl le
  have a : 1/J 5 < V 4/27000 := by
    rw [div_lt_div_iff₀ p (by norm_num)]
    linarith only [v,h.size_five le]
  have b : μ 5 ≤ μ 4 + 1/J 5 := h.drop 5 le_rfl le
  rcases eq_or_lt_of_le le with e | lt
  · have q : 1 ≤ μ 5 := e.symm ▸ h.hollow
    linarith only [large,a,b,q]
  have c : μ 6 ≤ μ 5 + 1/J 6 := h.drop 6 (by decide) lt
  have t := h.tail_loss 0 lt
  norm_num [scale] at t
  linarith only [large,a,b,c,t,h.loss_six lt large]

theorem j_five (le : 5 ≤ d) : 15/2 < J 5 := by
  by_contra! e
  linarith only [h.size_five le, h.diameter 5 le_rfl le,
    pow_le_pow_left₀ (h.pos 5 le_rfl le).le e 5]

theorem start (le : 5 ≤ d) : 84/100 ≤ μ 4 := by
  have b : μ 5 ≤ μ 4 + 1/J 5 := h.drop 5 le_rfl le
  linarith only [b,h.mu_five le,one_div_lt_one_div_of_lt (by norm_num) (h.j_five le)]

theorem cap (le : 5 ≤ d) (ceiling : μ 4 - 1/J 4 < 93/100) : J 4 ≤ 64 := by
  by_contra! e
  have b : μ 5 ≤ μ 4 + 1/J 5 := h.drop 5 le_rfl le
  have t : J 4 ≤ 2*J 5 := h.length 5 le_rfl le
  have s : 32 < J 5 := by linarith only [e,t]
  linarith only [b,h.mu_five le,ceiling,one_div_lt_one_div_of_lt (by norm_num) s,
    one_div_lt_one_div_of_lt (by norm_num) e]

end Tail

/-- Inputs from a hollow translate at scale m of a four-body of
diameter x and volume Y. D denotes the unit chord set volume. -/
structure FourAt (Y x m : ℝ) : Prop where
  data : ∃ D : ℝ,
    (∀ a : ℝ, m*x ≤ a → 2 ≤ a → 2*(m^4*Y) ≤ a^4) ∧
    (17/5 ≤ m*x → m^4*Y ≤ m*x*D) ∧
    (17/5 ≤ m*x → ∀ s, 3/5 < s → s ≤ m-1/x → Slice D s (2*(m*x)-2)) ∧
    (11 ≤ m*x → 99/100 ≤ m → D ≤ 25/4 → ∃ c : ℝ, 0 ≤ c ∧ c*(m*x-1) ≤ 1 ∧
      (99/100)^3*(43/6) ≤ 25/4*(1+c)^3 ∧ 16*(m^4*Y)*c ≤ 25*(1+c)^4)

namespace FourAt

theorem reflect {Y x : ℝ} (h : FourAt Y x (84/100))
    (a : ℝ) (lo : x ≤ a) (ma : 2 ≤ 84/100*a) : 2*Y ≤ a^4 := by
  obtain ⟨_,torus,_⟩ := h.data
  linarith only [torus _ (by linarith only [lo]) ma]

theorem test {Y x m : ℝ} (h : FourAt Y x m) (ml : 84/100 ≤ m) (lo : 17/5 ≤ m*x)
    (s : ℝ) (sl : 3/5 < s) (sh : s ≤ m-1/x) :
    ∃ D : ℝ, m^3*Y ≤ x*D ∧ Slice D s (2*m*x-2) := by
  obtain ⟨D,_,v,test,_⟩ := h.data
  refine ⟨D,?_,by rw [mul_assoc 2]; exact test lo s sl sh⟩
  apply (mul_le_mul_iff_right₀ (show 0 < m by linarith)).mp
  linarith only [v lo]

theorem final {Y x m : ℝ} (h : FourAt Y x m) (xp : 0 < x) (ml : 99/100 ≤ m) :
    Four (m^4*Y) := by
  obtain ⟨D,torus,vol,test,line⟩ := h.data
  refine ⟨m*x,D,fun l => torus _ l (by norm_num),vol,?_,fun l => line l ml⟩
  intro jl s sl su
  have mp : 0 < m := by linarith
  have sign : 0 ≤ 1-1/(m*x) := by
    rw [sub_nonneg,div_le_iff₀ (mul_pos mp xp)]
    linarith
  have eq : m*(1-1/(m*x)) = m-1/x := by field_simp
  exact test jl s sl (su.trans ((mul_le_mul_of_nonneg_right ml sign).trans_eq eq))

end FourAt

theorem descent {d : ℕ} {V J μ : ℕ → ℝ} (h : Tail d V J μ)
    (le : 5 ≤ d) (large : 75 < V 4) (xp : 0 < J 4)
    (ceiling : μ 4 - 1/J 4 < 93/100)
    (test : ∀ m : ℝ, 84/100 ≤ m → m ≤ 1 → m ≤ μ 4 → FourAt (V 4) (J 4) m)
    (unit : μ 4 ≤ 1) : False := by
  have w : Window (V 4) (J 4) (μ 4) := by
    refine ⟨xp,by linarith only [h.loss_four le large],h.start le,h.cap le ceiling,ceiling,
      (test _ le_rfl (by norm_num) (h.start le)).reflect,?_⟩
    intro m ml mh
    exact (test m ml (mh.trans unit) mh).test ml
  exact w.impossible large.le (fun l => (test _ (by norm_num) (by norm_num) l.le).final xp le_rfl)

end Hollow.Integral.Clipped

assert_kernel_only Hollow.Integral.Clipped.Tail.tail_chord
assert_kernel_only Hollow.Integral.Clipped.Tail.tail_loss
assert_kernel_only Hollow.Integral.Clipped.Tail.size_five
assert_kernel_only Hollow.Integral.Clipped.Tail.size_six
assert_kernel_only Hollow.Integral.Clipped.Tail.mu_five
assert_kernel_only Hollow.Integral.Clipped.Tail.loss_six
assert_kernel_only Hollow.Integral.Clipped.Tail.loss_four
assert_kernel_only Hollow.Integral.Clipped.Tail.j_five
assert_kernel_only Hollow.Integral.Clipped.Tail.start
assert_kernel_only Hollow.Integral.Clipped.Tail.cap
assert_kernel_only Hollow.Integral.Clipped.FourAt.reflect
assert_kernel_only Hollow.Integral.Clipped.FourAt.test
assert_kernel_only Hollow.Integral.Clipped.FourAt.final
assert_kernel_only Hollow.Integral.Clipped.descent
#print axioms Hollow.Integral.Clipped.descent
