module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityGap

@[expose] public section

/-! # A traceless one-spin insertion is odd under the singlet sign involution -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def Centered (f : Z → Bra) (g : Z → ℝ) : Prop := ∑ u, weight (f u) * g u = 0

def localOp (f : Z → Bra) (g : Z → ℝ) (a b : Bool) :=
  ∑ u, conj (f u a) * f u b * (g u : ℂ)

def bitSign (x : Bool) : ℂ := if x then -1 else 1

theorem Centered.reverse {f : Z → Bra} {g : Z → ℝ}
    (h : Centered f g) (a b : Bool) :
    localOp f g (!b) (!a) = -1 * bitSign a * bitSign b * localOp f g a b := by
  have e : localOp f g false false + localOp f g true true = 0 := by
    apply Eq.trans _ (show (2 : ℂ) * ((∑ u, weight (f u) * g u : ℝ) : ℂ) = 0 by
      rw [show (∑ u, weight (f u) * g u : ℝ) = 0 from h];simp)
    rw [localOp,localOp,←sum_add_distrib,Complex.ofReal_sum,mul_sum]
    exact sum_congr rfl fun i _ => by
      simp only [weight,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,
        Complex.ofReal_ofNat,Complex.normSq_eq_conj_mul_self]
      ring
  have t := eq_neg_of_add_eq_zero_left e
  cases a <;> cases b <;> simp [bitSign,t]

theorem Frame.reverse {f : Z → Bra} (h : Frame f) (a b : Bool) :
    localOp f (fun _ => 1) (!b) (!a) = bitSign a * bitSign b * localOp f (fun _ => 1) a b := by
  cases a <;> cases b <;> simp [localOp,bitSign,h _ _]

theorem sign_pattern (s : Bool) (x : Seed) : ∏ i, bitSign (pattern s x i) = 1 := by
  rw [Fintype.prod_sum_type]
  simp only [pattern,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  have e := Equiv.prod_comp (step s).symm (fun j => bitSign (atBit x j))
  simp only [e,←prod_mul_distrib]
  apply prod_eq_one
  intro i _
  cases atBit x i <;> simp [bitSign]

def invert : Seed ≃ Seed where
  toFun z := (!z.1,!z.2.1,!z.2.2)
  invFun z := (!z.1,!z.2.1,!z.2.2)
  left_inv z := by simp
  right_inv z := by simp

theorem invert_pattern (s : Bool) (x : Seed) (i : Site) :
    pattern s (invert x) i = !pattern s x i := by
  revert s x i
  decide +kernel

assert_kernel_only Centered.reverse
assert_kernel_only sign_pattern

end
end TetraStereo.Clar.Affinity
