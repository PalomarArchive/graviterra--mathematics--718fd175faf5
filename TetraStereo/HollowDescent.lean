module

public import TetraStereo.HollowDescentTests
public import TetraStereo.HollowIntegralTail

@[expose] public section

/-!
# Finite descent of hollow translates to rank four

At rank i, H i t should mean that some translate of t times the projected
polytope is hollow. We only require the one-step contraction rule for
this predicate. The induction constructs witnesses for actual test scales.
In particular this proof does not require a covering radius, continuity
of that radius, or a general inequality for sums of sets on a torus.

The only dependency from HollowIntegralTail is the natural-number
Sylvester growth computation (scale, scale_next and tail_size).
-/

namespace Hollow.Integral.Descent

/-- The flag is obtained by successive projections parallel to longest
lattice chords. Only the diameter and one step of Fubini are needed for
the volume in ranks four and higher. -/
structure Projections (d : ℕ) (V J : ℕ → ℝ) (H : ℕ → ℝ → Prop) : Prop where
  hollow : H d 1
  pos : ∀ i, 4 ≤ i → i ≤ d → 0 < J i
  diameter : ∀ i, 4 ≤ i → i ≤ d → V i ≤ J i ^ i
  volume : ∀ i, 4 ≤ i → i ≤ d → V i ≤ J i * V (i-1)
  length : ∀ i, 4 ≤ i → i ≤ d → J (i-1) ≤ 2*J i
  contract : ∀ i, 4 ≤ i → i ≤ d → ∀ t, H i t →
    ∀ s : ℝ, 0 < s → s ≤ t-1/J i → H (i-1) s

/-- The threshold for the top and all ranks from five up is the
square of the preceding Sylvester product. -/
def Large (d : ℕ) (V : ℕ → ℝ) : Prop :=
  ∀ i, 5 ≤ i → i ≤ d → (f 1 (i-1) : ℝ)^2 ≤ (i.factorial : ℝ)*V i

namespace Projections

variable {d : ℕ} {V J : ℕ → ℝ} {H : ℕ → ℝ → Prop}
    (h : Projections d V J H) (big : Large d V)
include h big

theorem tail_chord (n : ℕ) (le : n+7 ≤ d) : (scale n : ℝ) ≤ J (n+7) := by
  have q : ((n+7).factorial : ℝ) * (scale n : ℝ)^(n+7) ≤ (f 1 (n+6) : ℝ)^2 := by
    exact_mod_cast tail_size n
  have v := big (n+7) (by omega) le
  rw [show n+7-1=n+6 by omega] at v
  have p : (0:ℝ) < (n+7).factorial := by exact_mod_cast Nat.factorial_pos _
  have z := ((mul_le_mul_iff_right₀ p).mp (q.trans v)).trans
    (h.diameter (n+7) (by omega) le)
  by_contra! e
  exact z.not_gt (pow_lt_pow_left₀ e (h.pos _ (by omega) le).le (by omega))

/-- The shrinking budget halves as the starting rank rises by one. -/
theorem tail (n : ℕ) (le : n+6 ≤ d) :
    ∃ t : ℝ, H (n+6) t ∧ 1-t < 2/(scale n : ℝ) := by
  have p : (1500:ℝ) ≤ scale n := by
    have h' : 0 < (2:ℕ)^n := by positivity
    exact_mod_cast (show 1500 ≤ scale n by unfold scale; omega)
  have pr : (0:ℝ) < scale n := by linarith
  rcases eq_or_lt_of_le le with e | l
  · rw [e]
    exact ⟨1,h.hollow,by rw [sub_self]; positivity⟩
  obtain ⟨t,ht,bt⟩ := tail (n+1) (by omega)
  rw [show n+1+6=n+7 by omega] at ht
  rw [scale_next,Nat.cast_mul,Nat.cast_ofNat,
    show 2/(2*(scale n : ℝ)) = 1/(scale n : ℝ) by field_simp] at bt
  have c := one_div_le_one_div_of_le pr (h.tail_chord big n (by omega))
  have b : 1-(t-1/J (n+7)) < 2/(scale n : ℝ) := by
    rw [show 2/(scale n : ℝ) = 2*(1/(scale n : ℝ)) by ring]
    linarith only [bt,c]
  have a : 0 < t-1/J (n+7) := by
    linarith only [bt,c,one_div_le_one_div_of_le (by norm_num) p]
  exact ⟨_,h.contract (n+7) (by omega) (by omega) t ht _ a le_rfl,b⟩
termination_by d-(n+6)
decreasing_by omega

omit h in
theorem size_five (le : 5 ≤ d) : 27000 < V 5 := by
  have v := big 5 le_rfl le
  norm_num [f,Nat.factorial] at v
  linarith only [v]

omit h in
theorem size_six (le : 6 ≤ d) : 14000000000 < V 6 := by
  have v := big 6 (by decide) le
  norm_num [f,Nat.factorial] at v
  linarith only [v]

theorem six (le : 6 ≤ d) (large : 75 < V 4) :
    48 < J 6 ∧ 1/J 6 < V 4/702000 := by
  have p := h.pos 6 (by decide) le
  have v := size_six big le
  constructor
  · by_contra! e
    linarith only [v,h.diameter 6 (by decide) le,pow_le_pow_left₀ p.le e 6]
  have a : V 5 ≤ J 5 * V 4 := h.volume 5 (by decide) (by omega)
  have b : V 6 ≤ J 6 * V 5 := h.volume 6 (by decide) le
  have l : J 5 ≤ 2*J 6 := h.length 6 (by decide) le
  have y : 0 < V 4 := by linarith
  have vol : 7000000000 < (J 6)^2 * V 4 := by
    linarith only [v,b,mul_le_mul_of_nonneg_left a p.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l y.le) p.le]
  rw [div_lt_div_iff₀ p (by norm_num)]
  by_contra! e
  linarith only [mul_lt_mul_of_pos_right vol y,large,
    pow_le_pow_left₀ (mul_nonneg y.le p.le) e 2]

theorem five (le : 5 ≤ d) (large : 75 < V 4) :
    ∃ t : ℝ, H 5 t ∧ 977/1000 < t ∧ 9986/10000-V 4/702000 < t := by
  rcases eq_or_lt_of_le le with e | l
  · exact ⟨1,e.symm ▸ h.hollow,by norm_num,by linarith only [large]⟩
  obtain ⟨t,ht,bt⟩ := h.tail big 0 l
  norm_num [scale] at bt
  obtain ⟨j,k⟩ := h.six big l large
  have a : 977/1000 < t-1/J 6 := by
    linarith only [bt,one_div_lt_one_div_of_lt (by norm_num) j]
  exact ⟨_,h.contract 6 (by decide) l _ ht _ (by linarith only [a] : 0 < t-1/J 6)
    le_rfl,a,by linarith only [bt,k]⟩

/-- The rank-four test scale is obtained by explicit projection.
No estimate for a nonhomothetic four-dimensional body is needed. -/
theorem hollow99 (le : 5 ≤ d) (large : 75 < V 4) (base : 43/6 ≤ V 3)
    (three : ∀ s : ℝ, 3/5 < s → s ≤ 1 → H 3 s → ∃ j, j ≤ s*J 3 ∧ Three (s^3*V 3) s j) :
    H 4 (99/100) := by
  obtain ⟨u,hu,bu,cu⟩ := h.five big le large
  have p := h.pos 5 (by decide) le
  have v := size_five big le
  have j : 15/2 < J 5 := by
    by_contra! e
    linarith only [v,h.diameter 5 (by decide) le,pow_le_pow_left₀ p.le e 5]
  have a : 1/J 5 < V 4/27000 := by
    rw [div_lt_div_iff₀ p (by norm_num)]
    have w : V 5 ≤ J 5 * V 4 := h.volume 5 (by decide) le
    linarith only [w,v]
  let t := u-1/J 5
  have m : 843/1000 < t := by
    unfold t
    linarith only [bu,one_div_lt_one_div_of_lt (by norm_num) j]
  have loss : 9986/10000-V 4/26000 < t := by
    unfold t
    linarith only [cu,a]
  have ht : H 4 t := h.contract 5 (by decide) le _ hu t (by linarith only [m]) le_rfl
  have f4 : 4 ≤ d := by omega
  have w : Window (V 4) (J 4) (V 3) (J 3) t := by
    refine ⟨h.pos 4 le_rfl f4,base,h.volume 4 le_rfl f4,h.diameter 4 le_rfl f4,
      h.length 4 le_rfl f4,?_⟩
    intro s sl su sh
    exact three s sl su (h.contract 4 le_rfl f4 t ht s (by linarith only [sl]) sh)
  have x : J 4 ≤ 64 := by
    by_contra! e
    have l : J 4 ≤ 2*J 5 := h.length 5 (by decide) le
    have k : 32 < J 5 := by linarith only [e,l]
    have ce := w.ceiling
    unfold t at ce
    linarith only [bu,ce,one_div_lt_one_div_of_lt (by norm_num) k,
      one_div_lt_one_div_of_lt (by norm_num) e]
  exact h.contract 5 (by decide) le _ hu _ (by norm_num) (w.feedback m x loss).le

theorem impossible (le : 5 ≤ d) (large : 75 < V 4) (base : 43/6 ≤ V 3)
    (three : ∀ s : ℝ, 3/5 < s → s ≤ 1 → H 3 s → ∃ j, j ≤ s*J 3 ∧ Three (s^3*V 3) s j)
    (four : H 4 (99/100) → (99/100)^4 * V 4 < 71) : False := by
  linarith only [large,four (h.hollow99 big le large base three)]

end Projections

end Hollow.Integral.Descent
assert_kernel_only Hollow.Integral.Descent.Projections.tail_chord
#print axioms Hollow.Integral.Descent.Projections.tail_chord
assert_kernel_only Hollow.Integral.Descent.Projections.tail
#print axioms Hollow.Integral.Descent.Projections.tail
assert_kernel_only Hollow.Integral.Descent.Projections.size_five
#print axioms Hollow.Integral.Descent.Projections.size_five
assert_kernel_only Hollow.Integral.Descent.Projections.size_six
#print axioms Hollow.Integral.Descent.Projections.size_six
assert_kernel_only Hollow.Integral.Descent.Projections.six
#print axioms Hollow.Integral.Descent.Projections.six
assert_kernel_only Hollow.Integral.Descent.Projections.five
#print axioms Hollow.Integral.Descent.Projections.five
assert_kernel_only Hollow.Integral.Descent.Projections.hollow99
#print axioms Hollow.Integral.Descent.Projections.hollow99
assert_kernel_only Hollow.Integral.Descent.Projections.impossible
#print axioms Hollow.Integral.Descent.Projections.impossible
