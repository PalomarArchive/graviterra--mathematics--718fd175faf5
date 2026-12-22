module

public import TetraStereo.Engine.RingRotorSplitInverseFinite
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Rational certificates for finite information

The normalized denominator has degree equal to the clock length.
A Wronskian identity fixes the sign of every real pole residue.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count
open Bridge Polynomial

structure Fraction where
  P : ℝ[X]
  Q : ℝ[X]

def extend (p : Pair) (F : Fraction) : Fraction :=
  ⟨(C (p.u^2) + X*C (p.v^2))*F.P + C ((p.u+p.v)^2)*F.Q,
    (F.Q + F.P)*X + F.Q⟩

def frac : List Pair → Fraction
  | [] => ⟨0,1⟩
  | p :: l => extend p (frac l)

theorem degrees (l : List Pair) :
    (frac l).P.degree < (l.length : WithBot ℕ) ∧
    (frac l).Q.degree = (l.length : WithBot ℕ) ∧ (frac l).Q.Monic := by
  induction l with
  | nil => simp [frac]
  | cons p l ih =>
    obtain ⟨hp,hq,hm⟩ := ih
    have hl := hp.trans_eq hq.symm
    have hd : (((frac l).Q+(frac l).P)*X).degree = ((p::l).length : WithBot ℕ) := by
      rw [degree_mul_X,degree_add_eq_left_of_degree_lt hl,hq,List.length_cons,Nat.cast_add,
        Nat.cast_one]
    have he : (frac l).Q.degree < ((p::l).length : WithBot ℕ) := by
      rw [hq]; exact_mod_cast Nat.lt_succ_self _
    have hd' := he.trans_eq hd.symm
    refine ⟨?_, (degree_add_eq_left_of_degree_lt hd').trans hd,
      ((hm.add_of_left hl).mul monic_X).add_of_left hd'⟩
    simp only [frac,extend]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · have hb : (C (p.u^2) + X*C (p.v^2)).degree ≤ 1 := by
        apply (degree_add_le _ _).trans
        refine max_le (degree_C_le.trans zero_le_one) ?_
        apply (degree_mul_le _ _).trans
        rw [degree_X]
        exact (add_le_add le_rfl degree_C_le).trans (le_of_eq (add_zero _))
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (l.length:WithBot ℕ)]
      apply (degree_mul_le _ _).trans_lt
      exact (add_le_add_left hb _).trans_lt (WithBot.add_lt_add_left (by simp) hp)
    · apply (degree_mul_le _ _).trans_lt
      exact (add_le_add_left degree_C_le _).trans_lt (by rw [zero_add]; exact he)

theorem den_zero (l : List Pair) : (frac l).Q.eval 0 = 1 := by
  induction l with
  | nil => simp [frac]
  | cons p l ih => simp [frac,extend,ih]

theorem nonneg (l : List Pair) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (frac l).P.eval x ∧ 0 < (frac l).Q.eval x := by
  induction l with
  | nil => simp [frac]
  | cons p l ih =>
    obtain ⟨h₁,h₂⟩ := ih
    simp only [frac,extend,eval_add,eval_mul,eval_X,eval_C]
    constructor <;> positivity

theorem represented (l : List Pair) {x : ℝ} (hx : 0 < x) :
    record l x = (frac l).P.eval x / (frac l).Q.eval x := by
  induction l with
  | nil => simp [record,frac]
  | cons p l ih =>
    have hq := (nonneg l hx.le).2.ne'
    have hp := (nonneg l hx.le).1
    have hq' := (nonneg l hx.le).2
    have hd : 1+x+x*((frac l).P.eval x / (frac l).Q.eval x) ≠ 0 := by positivity
    have hd' : ((frac l).Q.eval x + (frac l).P.eval x)*x+(frac l).Q.eval x ≠ 0 := by positivity
    rw [record,add,ih,step]
    simp only [frac,extend,eval_add,eval_mul,eval_X,eval_C]
    field_simp
    ring

def W (F : Fraction) (x : ℝ) :=
  F.P.eval x * (derivative F.Q).eval x - (derivative F.P).eval x * F.Q.eval x

theorem wronskian (p : Pair) (F : Fraction) (x : ℝ) :
    W (extend p F) x = (p.u - p.v*x)^2 * W F x +
      ((p.u+p.v)*F.Q.eval x + p.u*F.P.eval x)^2 := by
  simp only [W,extend,derivative_add,derivative_mul,derivative_X,derivative_C,
    eval_add,eval_mul,eval_X,eval_C,eval_one,eval_zero]
  ring

theorem wronskian_pos {l : List Pair} (hl : l ≠ []) {x : ℝ} (hx : x < 0) :
    0 < W (frac l) x := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [frac,wronskian]
    have hu := p.hu
    have hv := p.hv
    by_cases h : l = []
    · subst l
      simp only [frac,W,eval_zero,eval_one,derivative_zero,derivative_one,
        mul_zero,mul_one,zero_sub,add_zero]
      positivity
    have hn : p.u - p.v*x ≠ 0 := ne_of_gt (by nlinarith)
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hn) (ih h)) (sq_nonneg _)

theorem pole_sign {l : List Pair} (hl : l ≠ []) {x : ℝ} (h : (frac l).Q.eval x = 0) :
    x < 0 ∧ 0 < (frac l).P.eval x * (derivative (frac l).Q).eval x := by
  have hx : x < 0 := lt_of_not_ge (fun he => (nonneg l he).2.ne' h)
  exact ⟨hx,by simpa [W,h] using wronskian_pos hl hx⟩

theorem distinct_roots {l : List Pair} (hl : l ≠ []) : (frac l).Q.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra! h
  obtain ⟨h₁,h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot (degrees l).2.2.ne_zero).mp h
  have hp := (pole_sign hl (x := a) h₁).2
  rw [show (derivative (frac l).Q).eval a = 0 from h₂,mul_zero] at hp
  exact (lt_irrefl _ hp)

assert_kernel_only degrees
assert_kernel_only den_zero
assert_kernel_only nonneg
assert_kernel_only represented
assert_kernel_only wronskian
assert_kernel_only wronskian_pos
assert_kernel_only pole_sign
assert_kernel_only distinct_roots
end TetraStereo.Engine.RingSaddle.Inverse.Count
end
