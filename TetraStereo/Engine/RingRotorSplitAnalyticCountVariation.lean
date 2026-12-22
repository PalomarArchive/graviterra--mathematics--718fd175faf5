module

public import TetraStereo.Engine.RingRotorSplitAnalyticCount

@[expose] public section

/-!
# Algebraic first variations of finite clocks

Each coordinate is a log parameter. Use the same label twice at the
final step to vary the final positive sum at fixed ratio.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count
open Bridge Polynomial

structure Label (ι : Type*) where
  p : Pair
  i : ι
  j : ι

variable {ι : Type*}

def base (l : List (Label ι)) := l.map Label.p

def Label.du (a : Label ι) (d : ι → ℝ) := a.p.u * d a.i
def Label.dv (a : Label ι) (d : ι → ℝ) := a.p.v * d a.j

def change (d : ι → ℝ) : List (Label ι) → Fraction
  | [] => ⟨0,0⟩
  | a::l =>
    let F := frac (base l)
    let D := change d l
    ⟨(C (2*a.p.u*a.du d) + X*C (2*a.p.v*a.dv d))*F.P +
      (C (a.p.u^2) + X*C (a.p.v^2))*D.P +
      (C (2*(a.p.u+a.p.v)*(a.du d+a.dv d))*F.Q + C ((a.p.u+a.p.v)^2)*D.Q),
      (D.Q + D.P)*X + D.Q⟩

private theorem deg_linear (a b : ℝ) : (C a + X*C b).degree ≤ 1 := by
  apply (degree_add_le _ _).trans
  refine max_le (degree_C_le.trans zero_le_one) ?_
  apply (degree_mul_le _ _).trans
  rw [degree_X]
  exact (add_le_add le_rfl degree_C_le).trans (le_of_eq (add_zero _))

private theorem deg_left {A : ℝ[X]} {n : ℕ} (a b : ℝ) (h : A.degree < (n : WithBot ℕ)) :
    ((C a + X*C b)*A).degree < ((n+1:ℕ) : WithBot ℕ) := by
  rw [Nat.cast_add,Nat.cast_one,add_comm (n : WithBot ℕ)]
  apply (degree_mul_le _ _).trans_lt
  exact (add_le_add_left (deg_linear a b) _).trans_lt (WithBot.add_lt_add_left (by simp) h)

private theorem deg_const {A : ℝ[X]} {n : ℕ} (a : ℝ) (h : A.degree ≤ (n : WithBot ℕ)) :
    (C a*A).degree < ((n+1:ℕ) : WithBot ℕ) := by
  apply (degree_mul_le _ _).trans_lt
  apply (add_le_add degree_C_le h).trans_lt
  rw [zero_add]
  exact_mod_cast Nat.lt_succ_self _

theorem change_degrees (l : List (Label ι)) (d : ι → ℝ) :
    (change d l).P.degree < ((base l).length : WithBot ℕ) ∧
    (change d l).Q.degree < ((base l).length : WithBot ℕ) ∧
    (change d l).Q.eval 0 = 0 := by
  induction l with
  | nil => simp [change,base]
  | cons a l ih =>
    obtain ⟨hp,hq,hz⟩ := ih
    obtain ⟨hp',hq',_⟩ := degrees (base l)
    rw [show base (a::l) = a.p :: base l from rfl,List.length_cons]
    simp only [change]
    refine ⟨?_,?_,by simp [hz]⟩
    · apply (degree_add_le _ _).trans_lt
      exact max_lt ((degree_add_le _ _).trans_lt (max_lt (deg_left _ _ hp') (deg_left _ _ hp)))
        ((degree_add_le _ _).trans_lt (max_lt (deg_const _ hq'.le) (deg_const _ hq.le)))
    · apply (degree_add_le _ _).trans_lt
      apply max_lt
      · rw [degree_mul_X,Nat.cast_add,Nat.cast_one]
        exact WithBot.add_lt_add_right (by simp) ((degree_add_le _ _).trans_lt (max_lt hq hp))
      · exact hq.trans (by exact_mod_cast Nat.lt_succ_self _)

def cross (l : List (Label ι)) (d : ι → ℝ) :=
  (frac (base l)).P * (change d l).Q - (change d l).P * (frac (base l)).Q

theorem cross_cons (a : Label ι) (l : List (Label ι)) (d : ι → ℝ) :
    cross (a::l) d = (C a.p.u - C a.p.v * X)^2 * cross l d -
      C 2 * ((C (a.p.u * a.du d) + X * C (a.p.v * a.dv d)) * (frac (base l)).P +
      C ((a.p.u+a.p.v)*(a.du d+a.dv d)) * (frac (base l)).Q) * (frac (base (a::l))).Q := by
  simp only [cross,show base (a::l) = a.p :: base l from rfl,frac,extend,change,
    map_mul,map_add,map_pow]
  ring

theorem sum_zero (a : Label ι) (l : List (Label ι)) (d : ι → ℝ)
    (h : cross (a::l) d = 0) : a.du d + a.dv d = 0 := by
  let x := critical a.p
  have hx := critical_pos a.p
  have hu := a.p.hu
  have hv := a.p.hv
  have he : a.p.v*x = a.p.u := mul_div_cancel₀ _ hv.ne'
  have hn := (nonneg (base l) hx.le).1
  have hq := (nonneg (base l) hx.le).2
  have hr := (nonneg (base (a::l)) hx.le).2
  have hp : 0 < 2 * (a.p.u*(frac (base l)).P.eval x +
      (a.p.u+a.p.v)*(frac (base l)).Q.eval x) * (frac (base (a::l))).Q.eval x := by
    unfold x
    positivity
  rw [cross_cons] at h
  have hh := congrArg (eval x) h
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C,eval_zero,he,sub_self,
    zero_pow (by decide : 2 ≠ 0),zero_mul,zero_sub,neg_eq_zero] at hh
  apply (mul_eq_zero.mp _).resolve_left hp.ne'
  rw [show x * (a.p.v * a.dv d) = a.p.u * a.dv d by rw [← mul_assoc,mul_comm x,he]] at hh
  linear_combination hh

theorem head_zero (a : Label ι) (l : List (Label ι)) (d : ι → ℝ)
    (hl : l ≠ []) (h : cross (a::l) d = 0) :
    d a.i = 0 ∧ d a.j = 0 ∧ cross l d = 0 := by
  have he := sum_zero a l d h
  have hδ : a.dv d = -(a.du d) := by linarith
  let L : ℝ[X] := C a.p.u - C a.p.v * X
  have hn : L ≠ 0 := by
    intro hh
    have H := congrArg (eval 0) hh
    exact a.p.hu.ne' (by simpa [L] using H)
  have hf : L * (L * cross l d - C 2 * C (a.du d) * (frac (base l)).P *
      (frac (base (a::l))).Q) = 0 := by
    rw [← h,cross_cons,hδ]
    simp only [L,map_mul,map_add,map_neg]
    ring
  have hh := (mul_eq_zero.mp hf).resolve_left hn
  have hx := critical_pos a.p
  have hq := (nonneg (base (a::l)) hx.le).2
  have hp : 0 < (frac (base l)).P.eval (critical a.p) := by
    cases l with
    | nil => contradiction
    | cons b l =>
      have hpos := record_pos b.p (base l) _ hx
      rw [represented _ hx] at hpos
      exact (div_pos_iff_of_pos_right (nonneg _ hx.le).2).mp hpos
  have hv : a.p.v*critical a.p = a.p.u := mul_div_cancel₀ _ a.p.hv.ne'
  have H := congrArg (eval (critical a.p)) hh
  simp only [L,eval_mul,eval_X,eval_sub,eval_C,eval_zero,hv,sub_self,zero_mul,
    zero_sub,neg_eq_zero] at H
  have hu : a.du d = 0 := by simpa [mul_eq_zero,hp.ne',hq.ne'] using H
  rw [hu] at he hh
  simp only [map_zero,mul_zero,zero_mul,sub_zero] at hh
  refine ⟨(mul_eq_zero.mp hu).resolve_left a.p.hu.ne',?_,(mul_eq_zero.mp hh).resolve_left hn⟩
  exact (mul_eq_zero.mp (show a.dv d = 0 by simpa using he)).resolve_left a.p.hv.ne'

assert_kernel_only change_degrees
assert_kernel_only cross_cons
assert_kernel_only sum_zero
assert_kernel_only head_zero
end TetraStereo.Engine.RingSaddle.Inverse.Count
end
