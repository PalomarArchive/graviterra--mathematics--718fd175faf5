module

public import TetraStereo.Engine.RingRotorSplitBridge
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Constant split and the critical window
A finite geometric sum removes the apparent singularity of diagonalization
at the repeated root. This also handles sequences crossing that root
arbitrarily often in the critical scaling. Here b is the noise amplitude.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Window
open Filter Topology Real Bridge Finset

def A (b : ℝ) := 1+b^2
def B (a r b : ℝ) := r^2+b^2*a^2
def g (a r : ℝ) := (r+a)^2
def D (a r b : ℝ) := A b - B a r b
def gap (a r b : ℝ) := √(D a r b ^ 2 + 4*b^2*g a r)
def root (a r b : ℝ) := (A b+B a r b+gap a r b)/2
def C (a r b : ℝ) := (D a r b+gap a r b)/2
def ratio (a r b : ℝ) := 1-gap a r b/root a r b
def geom (p : ℝ) (n : ℕ) := ∑ i ∈ range n, p^i
def den (a r b : ℝ) (n : ℕ) :=
  root a r b * ratio a r b ^ n + C a r b * geom (ratio a r b) n

variable (a r b : ℝ)

theorem gap_sq : gap a r b ^ 2 = D a r b ^ 2 + 4*b^2*g a r := by
  unfold gap g
  rw [Real.sq_sqrt (by positivity)]

theorem root_pos : 0 < root a r b := by
  unfold root A B gap
  positivity

theorem ratio_bounds : ratio a r b ∈ Set.Icc (0:ℝ) 1 := by
  have h := root_pos a r b
  have hd : 0 ≤ gap a r b := Real.sqrt_nonneg _
  have hg : gap a r b ≤ A b + B a r b := by
    have ht : 0 ≤ A b+B a r b := by unfold A B; positivity
    have hi : (A b+B a r b)^2 - gap a r b^2 = 4*(r-b^2*a)^2 := by
      rw [gap_sq]
      unfold D A B g
      ring
    nlinarith [sq_nonneg (r-b^2*a)]
  unfold ratio
  refine ⟨sub_nonneg.mpr ((div_le_one h).mpr ?_), sub_le_self _ (div_nonneg hd h.le)⟩
  unfold root
  linarith


theorem roots :
    B a r b + C a r b = root a r b ∧
    A b = root a r b * ratio a r b + C a r b ∧
    b^2*g a r + A b * C a r b = root a r b * C a r b := by
  have h := root_pos a r b
  refine ⟨by unfold C D root; ring, ?_, ?_⟩
  · rw [ratio, mul_sub, mul_div_cancel₀ _ h.ne']
    unfold root C D
    ring
  · have hd := gap_sq a r b
    unfold C root
    unfold D at *
    nlinarith only [hd]

theorem den_step (n : ℕ) :
    b^2*g a r * geom (ratio a r b) n + A b*den a r b n =
      root a r b * den a r b (n+1) := by
  obtain ⟨_,h₁,h₂⟩ := roots a r b
  unfold den geom
  rw [sum_range_succ, pow_succ]
  linear_combination (root a r b * ratio a r b ^ n) * h₁ +
    (∑ i ∈ range n, ratio a r b ^ i) * h₂

theorem den_pos (n : ℕ) : 0 < den a r b n := by
  have h := root_pos a r b
  have hp := (ratio_bounds a r b).1
  induction n with
  | zero => simpa [den, geom] using h
  | succ n ih =>
    apply pos_of_mul_pos_right _ h.le
    rw [← den_step]
    unfold g geom A
    positivity

theorem exact_formula (n : ℕ) :
    info a (b^2) (List.replicate n r) = g a r * geom (ratio a r b) n / den a r b n := by
  induction n with
  | zero => simp [geom, info]
  | succ n ih =>
    rw [List.replicate_succ, info, ih]
    have h₁ := den_pos a r b (n+1)
    have h₀ := den_pos a r b n
    have hp := (ratio_bounds a r b).1
    have hs : 0 ≤ geom (ratio a r b) n := by unfold geom; positivity
    have hg : 0 ≤ g a r := sq_nonneg _
    have ha : 0 < A b := by unfold A; positivity
    have hh : B a r b * geom (ratio a r b) n + den a r b n =
        root a r b * geom (ratio a r b) (n+1) := by
      unfold den geom
      rw [sum_range_succ]
      linear_combination (∑ i ∈ range n, ratio a r b ^ i) * (roots a r b).1
    change (g a r + B a r b * (g a r * geom (ratio a r b) n / den a r b n)) /
      (A b + b^2 * (g a r * geom (ratio a r b) n / den a r b n)) = _
    rw [div_eq_div_iff (by positivity) h₁.ne']
    field_simp
    linear_combination g a r * den a r b (n+1) * hh -
      g a r * geom (ratio a r b) (n+1) * den_step a r b n


theorem closed (hd : 0 < gap a r b) (n : ℕ) :
    let z := ratio a r b ^ n
    info a (b^2) (List.replicate n r) =
      2*g a r*(1-z) / (D a r b+gap a r b+(gap a r b-D a r b)*z) := by
  dsimp only
  have h := root_pos a r b
  have hm : 1 - ratio a r b ^ n = geom (ratio a r b) n * (gap a r b/root a r b) := by
    rw [← geom_sum_mul_neg]
    simp [geom, ratio]
  have hk : D a r b+gap a r b + (gap a r b-D a r b)*ratio a r b^n =
      2*den a r b n * (gap a r b/root a r b) := by
    unfold den C
    field_simp at hm ⊢
    linear_combination (D a r b+gap a r b)*hm
  rw [exact_formula, hk, hm]
  have hden := den_pos a r b n
  field_simp

theorem repeated (n : ℕ) :
    info a 0 (List.replicate n 1) = (n:ℝ)*g a 1 := by
  induction n with
  | zero => simp [info]
  | succ n ih => rw [List.replicate_succ, info, step_zero, ih, Nat.cast_succ, g]; ring

def average (w : ℝ) := if w = 0 then 1 else (1-exp (-(2*w))) / (2*w)

theorem avg_pos {w : ℝ} (hw : 0 ≤ w) : 0 < average w := by
  unfold average
  split
  · exact one_pos
  · have hp : 0 < w := by grind
    exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by positivity)

theorem geometric {p : ℕ → ℝ} {w : ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0:ℝ) 1)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1-p n)) atTop (𝓝 (2*w))) :
    Tendsto (fun n => p n ^ n) atTop (𝓝 (exp (-(2*w)))) ∧
    Tendsto (fun n => geom (p n) n / (n:ℝ)) atTop (𝓝 (average w)) := by
  have ht : Tendsto (fun n => p n ^ n) atTop (𝓝 (exp (-(2*w)))) := by
    simpa using Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => -(1-p n))
      (t := -(2*w)) (by simpa only [mul_neg] using hg.neg)
  refine ⟨ht, ?_⟩
  by_cases hw : w = 0
  · subst w
    simp [average] at ht ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [le_div_iff₀ (by positivity), mul_comm]
      simpa [geom] using (Finset.sum_le_sum (s := range n) fun i hi =>
        pow_le_pow_of_le_one (hp n).1 (hp n).2 (le_of_lt (mem_range.mp hi)))
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [div_le_iff₀ (by positivity), one_mul]
      simpa [geom] using (Finset.sum_le_sum (s := range n) fun i _ =>
        (show p n ^ i ≤ 1 from pow_le_one₀ (hp n).1 (hp n).2))
  · have hn : 2*w ≠ 0 := by positivity
    rw [average, ite_eq_right hw]
    apply ((tendsto_const_nhds.sub ht).div hg hn).congr'
    filter_upwards [hg.eventually_ne hn] with n hn'
    have hc := right_ne_zero_of_mul hn'
    change (1-p n^n) / ((n:ℝ)*(1-p n)) = _
    rw [← geom_sum_mul_neg, geom]
    field_simp

theorem unscale {r : ℕ → ℝ} {u : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*r n) atTop (𝓝 u)) :
    Tendsto r atTop (𝓝 0) := by
  have ht := h.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  field_simp


variable {a : ℝ} {R E : ℕ → ℝ} {u z : ℝ}

theorem scaled (ha : 0 ≤ a) (hr : Tendsto (fun n : ℕ => (n:ℝ)*(R n-1)) atTop (𝓝 u))
    (he : Tendsto (fun n : ℕ => (n:ℝ)*(1+a)*E n) atTop (𝓝 z)) :
    Tendsto R atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*D a (R n) (E n)) atTop (𝓝 (-2*u)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*gap a (R n) (E n)) atTop (𝓝 (2*√(u^2+z^2))) := by
  have hp : 0 < 1+a := by positivity
  have hr' : Tendsto R atTop (𝓝 1) := by simpa using (unscale hr).add_const 1
  have hb : Tendsto (fun n : ℕ => (n:ℝ)*E n) atTop (𝓝 (z/(1+a))) := by
    apply (he.div_const (1+a)).congr'
    filter_upwards with n
    field_simp
  have he' := unscale hb

  have hd : Tendsto (fun n : ℕ => (n:ℝ)*D a (R n) (E n)) atTop (𝓝 (-2*u)) := by
    have H := (hr.mul (hr'.add_const 1)).neg.add ((hb.mul he').mul_const (1-a^2))
    rw [show -(u*(1+1)) + z/(1+a)*0*(1-a^2) = -2*u by ring] at H
    apply H.congr'
    filter_upwards with n
    unfold D A B
    ring
  refine ⟨hr',he',hd,?_⟩
  have H := ((hd.pow 2).add (((hb.mul (hr'.add_const a)).pow 2).const_mul 4)).sqrt
  rw [div_mul_cancel₀ _ hp.ne', show (-2*u)^2 + 4*z^2 = 2^2*(u^2+z^2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at H
  apply H.congr'
  filter_upwards with n
  unfold gap g
  conv_rhs =>
    lhs
    rw [← Real.sqrt_sq (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring


def width (u z : ℝ) := √(u^2+z^2)

theorem limits (ha : 0 ≤ a) (hr : Tendsto (fun n : ℕ => (n:ℝ)*(R n-1)) atTop (𝓝 u))
    (he : Tendsto (fun n : ℕ => (n:ℝ)*(1+a)*E n) atTop (𝓝 z)) :
    Tendsto (fun n => den a (R n) (E n) n) atTop
      (𝓝 (exp (-(2*width u z))+(width u z-u)*average (width u z))) ∧
    Tendsto (fun n => geom (ratio a (R n) (E n)) n / (n:ℝ)) atTop (𝓝 (average (width u z))) := by
  obtain ⟨hr',he',hd,hg⟩ := scaled ha hr he
  have hroot : Tendsto (fun n => root a (R n) (E n)) atTop (𝓝 1) := by
    have H := (((tendsto_const_nhds (x := (1:ℝ))).add (he'.pow 2)).add
      ((hr'.pow 2).add ((he'.pow 2).mul_const (a^2)))).add (unscale hg)
    unfold root A B
    simpa using H.div_const 2
  have hratio : Tendsto (fun n : ℕ => (n:ℝ)*(1-ratio a (R n) (E n))) atTop
      (𝓝 (2*width u z)) := by
    simpa [ratio, width, ← mul_div_assoc] using! hg.div hroot one_ne_zero
  obtain ⟨hz,hs⟩ := geometric (fun n => ratio_bounds a (R n) (E n)) hratio
  have hc : Tendsto (fun n : ℕ => (n:ℝ)*C a (R n) (E n)) atTop (𝓝 (width u z-u)) := by
    have H := (hd.add hg).div_const 2
    rw [show (-2*u + 2*√(u^2+z^2))/2 = width u z-u by unfold width; ring] at H
    simpa only [C, ← mul_div_assoc, mul_add] using H
  refine ⟨?_,hs⟩
  have H := (hroot.mul hz).add (hc.mul hs)
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold den
  field_simp


/-- w coth w, extended at zero and expressed through exp(-2w). -/
def cothProduct (w : ℝ) :=
  if w = 0 then 1 else w * (1+exp (-(2*w)))/(1-exp (-(2*w)))

theorem critical (ha : 0 ≤ a) (hr : Tendsto (fun n : ℕ => (n:ℝ)*(R n-1)) atTop (𝓝 u))
    (he : Tendsto (fun n : ℕ => (n:ℝ)*(1+a)*E n) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => info a (E n ^ 2) (List.replicate n (R n)) /
        ((n:ℝ)*(1+a)^2)) atTop (𝓝 (1/(cothProduct (width u z)-u))) := by
  let w := width u z
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hu : u ≤ w := by
    have heq : w^2 = u^2+z^2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg z]
  have hs := avg_pos hw
  have hv : 0 < exp (-(2*w))+(w-u)*average w :=
    add_pos_of_pos_of_nonneg (exp_pos _) (mul_nonneg (sub_nonneg.mpr hu) hs.le)
  have heq : average w * (cothProduct w-u) = exp (-(2*w))+(w-u)*average w := by
    by_cases h : w = 0
    · simp [h, average, cothProduct]
      ring
    have hd : 0 < 1-exp (-(2*w)) := sub_pos.mpr (exp_lt_one_iff.mpr (by
      have : 0 < w := lt_of_le_of_ne hw (Ne.symm h)
      linarith))
    rw [average, cothProduct, ite_eq_right h, ite_eq_right h]
    field_simp
    ring
  obtain ⟨hd,hg⟩ := limits ha hr he
  have hr' := (scaled ha hr he).1
  have H := ((((hr'.add_const a).pow 2).mul hg).div hd hv.ne').div_const ((1+a)^2)
  have hpos : 0 < 1+a := by positivity
  have heql : (1+a)^2*average w / (exp (-(2*w)) + (w-u)*average w) / (1+a)^2 =
      1 / (cothProduct w-u) := by
    rw [← heq]
    field_simp
  rw [heql] at H
  apply H.congr'
  filter_upwards with n
  rw [exact_formula, g]
  rw [Pi.div_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end TetraStereo.Engine.RingSaddle.Window
