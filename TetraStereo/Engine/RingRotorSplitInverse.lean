module

public import TetraStereo.Engine.RingRotorSplitBridge

@[expose] public section

/-!
# Recovering the two scaled coefficients of a split step

The scalar argument is the positive extra displacement variance. Two simple
order bounds on a tail suffice to recover its value even at the one variance
where the head update is independent of that tail.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge

@[ext] structure Pair where
  u : ℝ
  v : ℝ
  hu : 0 < u
  hv : 0 < v

abbrev Curve := ℝ → ℝ
def Agree (K L : Curve) := ∀ x, 0 < x → K x = L x
def Pos (K : Curve) := ∀ x, 0 < x → 0 < K x
def Regular (K : Curve) :=
  (∀ x, 0 < x → 0 ≤ K x) ∧
  ∀ x y, 0 < x → x ≤ y → K y ≤ K x ∧ x * K x ≤ y * K y

def add (p : Pair) (W : Curve) (x : ℝ) := step p.v x p.u (W x)
def critical (p : Pair) := p.u / p.v
def total (p : Pair) := p.u + p.v

theorem critical_pos (p : Pair) : 0 < critical p := div_pos p.hu p.hv

theorem add_pos (p : Pair) {W : Curve} (hW : Regular W) : Pos (add p W) := by
  intro x hx
  have hu := p.hu
  have hv := p.hv
  have hw := hW.1 x hx
  unfold add step
  positivity

theorem add_regular (p : Pair) {W : Curve} (hW : Regular W) : Regular (add p W) := by
  refine ⟨fun x hx => (add_pos p hW x hx).le, ?_⟩
  intro x y hx hxy
  have hy := lt_of_lt_of_le hx hxy
  obtain ⟨hw,hw'⟩ := hW.2 x y hx hxy
  have X := step_minimum p.v p.u 1 hx (hW.1 x hx)
  have Y := step_minimum p.v p.u 1 hy (hW.1 y hy)
  simp only [one_pow,mul_one] at X Y
  obtain ⟨z,hz⟩ := X.1
  obtain ⟨w,hwz⟩ := Y.1
  constructor
  · apply (Y.2 (Set.mem_range_self z)).trans
    unfold add
    rw [← hz]
    unfold cost
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left
      (sq_nonneg _) hx hxy)) (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  · apply (mul_le_mul_of_nonneg_left (X.2 (Set.mem_range_self w)) hx.le).trans
    unfold add
    rw [← hwz]
    unfold cost
    simp only [mul_add, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne', ← mul_assoc]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hxy (sq_nonneg _)) le_rfl)
      (mul_le_mul_of_nonneg_right hw' (sq_nonneg _))

theorem weighted (p : Pair) {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    (1+x)*step p.v x p.u a = total p ^ 2 +
    (p.u-p.v*x)^2 * a / (1+x+x*a) := by
  have hd : 0 < 1+x+x*a := by positivity
  unfold step total
  field_simp
  ring

theorem loss (p : Pair) {a : ℝ} (ha : 0 ≤ a) :
    (1+critical p)*step p.v (critical p) p.u a = total p ^ 2 := by
  rw [weighted p (critical_pos p) ha, critical, mul_div_cancel₀ _ p.hv.ne']
  simp

theorem unique_min (p : Pair) {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    total p ^ 2 ≤ (1+x)*step p.v x p.u a ∧
    ((1+x)*step p.v x p.u a = total p ^ 2 ↔ x = critical p) := by
  rw [weighted p hx ha.le]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have hd : 0 < 1+x+x*a := by positivity
  simp only [add_eq_left, div_eq_zero_iff, hd.ne', or_false, mul_eq_zero,
    ha.ne', sq_eq_zero_iff, sub_eq_zero, critical, eq_div_iff p.hv.ne']
  rw [mul_comm x, eq_comm]

theorem difference (p : Pair) {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    step p.v x p.u a - step p.v x p.u b =
      (p.u-p.v*x)^2*(a-b)/((1+x+x*a)*(1+x+x*b)) := by
  have hd : 0 < 1+x+x*a := by positivity
  have hd' : 0 < 1+x+x*b := by positivity
  unfold step
  field_simp
  ring

private theorem extend_le {A B : Curve} (hA : Regular A) (hB : Regular B)
    {t : ℝ} (h : ∀ x, 0 < x → x ≠ t → A x = B x) (x : ℝ) (hx : 0 < x) :
    A x ≤ B x := by
  by_cases he : x = t
  · by_contra! hg
    have hb := hB.1 x hx
    let d := x * (A x - B x) / (1+B x)
    have hd : 0 < d := div_pos (mul_pos hx (sub_pos.mpr hg)) (by positivity)
    have hd' : d * (1+B x) = x * (A x - B x) :=
      div_mul_cancel₀ _ (by positivity)
    have hs : x < x+d := lt_add_of_pos_right x hd
    have hr := (hA.2 x (x+d) hx hs.le).2
    rw [h _ (hx.trans hs) (by rw [← he]; exact hs.ne')] at hr
    have hk := mul_le_mul_of_nonneg_left (hB.2 x (x+d) hx hs.le).1 (hx.trans hs).le
    nlinarith only [hr,hk,hd',hd]
  · exact (h x hx he).le

theorem strip (p : Pair) {A B : Curve} (hA : Regular A) (hB : Regular B)
    (h : Agree (add p A) (add p B)) : Agree A B := by
  have he (x : ℝ) (hx : 0 < x) (hne : x ≠ critical p) : A x = B x := by
    have hn : p.u-p.v*x ≠ 0 := by
      intro hc
      apply hne
      rw [critical,eq_div_iff p.hv.ne', mul_comm]
      exact (sub_eq_zero.mp hc).symm
    have hd := difference p hx (hA.1 x hx) (hB.1 x hx)
    have hh := sub_eq_zero.mpr (h x hx)
    unfold add at hh
    rw [hd] at hh
    have ha := hA.1 x hx
    have hb := hB.1 x hx
    have hs := (div_eq_zero_iff.mp hh).resolve_right (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hn))
  intro x hx
  exact le_antisymm (extend_le hA hB he x hx)
    (extend_le hB hA (fun t ht hne => (he t ht hne).symm) x hx)

theorem identify {p q : Pair} {A B : Curve} (hA : Regular A) (hB : Pos B)
    (h : Agree (add p A) (add q B)) : p = q := by
  have h₁ := h (critical p) (critical_pos p)
  have h₂ := h (critical q) (critical_pos q)
  unfold add at h₁ h₂
  obtain ⟨h₃,h₄⟩ := unique_min q (critical_pos p) (hB _ (critical_pos p))
  have h₅ : total p ^ 2 ≤ (1+critical q) * step p.v (critical q) p.u (A (critical q)) := by
    have hx := critical_pos q
    have ha := hA.1 _ hx
    rw [weighted p hx ha]
    exact le_add_of_nonneg_right (by positivity)
  rw [← h₁,loss p (hA.1 _ (critical_pos p))] at h₃ h₄
  rw [h₂,loss q (hB _ (critical_pos q)).le] at h₅
  have he := h₄.mp (le_antisymm h₅ h₃)
  have hprod := (div_eq_div_iff p.hv.ne' q.hv.ne').mp he
  have hsum : p.u+p.v = q.u+q.v := by
    unfold total at h₃ h₅
    have hp := add_pos_of_pos_of_nonneg p.hu p.hv.le
    have hq := add_pos_of_pos_of_nonneg q.hu q.hv.le
    nlinarith
  have hv : p.v = q.v := by
    apply mul_left_cancel₀ (add_pos_of_pos_of_nonneg p.hu p.hv.le).ne'
    nlinarith only [congrArg (fun t => t * p.v) hsum,hprod]
  exact Pair.ext (by linarith) hv

assert_kernel_only add_regular
assert_kernel_only add_pos
assert_kernel_only weighted
assert_kernel_only loss
assert_kernel_only unique_min
assert_kernel_only difference
assert_kernel_only strip
assert_kernel_only identify

end TetraStereo.Engine.RingSaddle.Inverse
end
