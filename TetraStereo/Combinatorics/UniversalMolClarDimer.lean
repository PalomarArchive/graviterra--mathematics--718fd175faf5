module

public import TetraStereo.Combinatorics.UniversalMolClarLeakage

@[expose] public section

/-! # A frozen singlet and the two-site test for its support -/
namespace TetraStereo.Clar.Quantum.Dimer
open Finset
open scoped Classical ComplexConjugate
noncomputable section

abbrev State := Spin Bool
def spin (a b : Bool) : State := fun i => if i then b else a
def d : ℂ := (Real.sqrt 2 : ℂ)⁻¹
def V : Code Unit State := fun _ x =>
  if x false = x true then 0 else if x false then -d else d

theorem sum_four (f : State → ℂ) :
    ∑ x, f x = f (spin false false) + f (spin false true) +
      (f (spin true false) + f (spin true true)) := by
  rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd Bool).symm,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change f (spin true true) + f (spin true false) +
    (f (spin false true) + f (spin false false)) = _
  ring

theorem all_four {p : State → Prop} (h : ∀ a b, p (spin a b)) : ∀ x, p x := by
  intro x
  have e : x = spin (x false) (x true) := by funext i;cases i <;> rfl
  rw [e]
  exact h _ _

theorem d_sq : d * d = (2 : ℂ)⁻¹ := by
  rw [d,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem d_ne : d ≠ 0 := left_ne_zero_of_mul (by rw [d_sq];norm_num : d*d ≠ 0)
@[simp] theorem d_real : conj d = d := by simp [d]

theorem ortho : Ortho V 1 := by
  refine ⟨one_ne_zero,?_⟩
  funext a b
  cases a
  cases b
  rw [pull,form_eye,sum_four]
  norm_num [V,spin,d_sq,eye,scaled]

def parent := eye + swap false true
def symm (v : State → ℂ) (x : State) := v x + v (exchange false true x)

theorem positive (v : State → ℂ) :
    2 * (form v v parent).re = ∑ x, Complex.normSq (symm v x) := by
  have e : (∑ x, conj (v (exchange false true x)) * symm v x) =
      ∑ x, conj (v x) * symm v x := by
    conv_rhs => rw [← Equiv.sum_comp (switch false true)]
    apply sum_congr rfl
    intro x _
    change _ = conj (v (exchange false true x)) * symm v (exchange false true x)
    rw [symm,symm,exchange_inv,add_comm]
  have h : ∑ x, conj (symm v x) * symm v x = 2 * form v v parent := by
    have t (x) : conj (symm v x) = conj (v x) + conj (v (exchange false true x)) := map_add ..
    simp only [t,add_mul,sum_add_distrib,e]
    rw [parent,form_add,form_eye,form_swap]
    simp only [symm,mul_add,sum_add_distrib]
    ring
  have g := congrArg Complex.re h
  simp only [← Complex.normSq_eq_conj_mul_self,Complex.re_sum,Complex.ofReal_re] at g
  rw [g,Complex.mul_re]
  norm_num

theorem exchange_spin (a b : Bool) : exchange false true (spin a b) = spin b a := by
  funext i
  cases i <;> simp [spin,exchange]

theorem kernel (v : State → ℂ) : (∀ x, symm v x = 0) ↔ InCode V v := by
  constructor
  · intro h
    refine ⟨fun _ => v (spin false true) / d,funext (all_four ?_)⟩
    intro a b
    have e := h (spin a b)
    rw [symm,exchange_spin] at e
    cases a <;> cases b <;> simp [lift,V,spin,d_ne]
    all_goals first | linear_combination e / 2 | linear_combination e
  · rintro ⟨a,rfl⟩
    apply all_four
    intro i j
    rw [symm,exchange_spin]
    cases i <;> cases j <;> simp [lift,V,spin]

theorem witness : HasWitness V := by
  refine ⟨parent,.add (.atom (.inl rfl)) (.atom (.inr ⟨false,true,by decide,rfl⟩)),?_,?_⟩
  · intro v
    have h : 0 ≤ 2 * (form v v parent).re := by
      rw [positive]
      exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  · intro v
    rw [← kernel,← mul_eq_zero_iff_left (by norm_num : (2 : ℝ) ≠ 0),positive]
    simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
      Complex.normSq_eq_zero,mem_univ,forall_true_left]

assert_kernel_only ortho
assert_kernel_only witness
end
end TetraStereo.Clar.Quantum.Dimer
