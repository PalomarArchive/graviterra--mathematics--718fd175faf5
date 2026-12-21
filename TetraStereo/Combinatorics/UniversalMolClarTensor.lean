module

public import TetraStereo.Combinatorics.UniversalMolClarQuantum

@[expose] public section

/-! # Products of local observables

All factorization identities are on observables or encodings. They
place no product-state assumption on the input or its competitor.
-/
namespace TetraStereo.Clar.Quantum
open Finset
open scoped ComplexConjugate Classical
noncomputable section

variable {J H L U : Type*} [Fintype J]
def tens (V : J → Code L H) : Code (J → L) (J → H) :=
  fun x y => ∏ j, V j (x j) (y j)

def power (J : Type*) [Fintype J] (V : Code L H) := tens (fun _ : J => V)

theorem tens_eye : tens (fun _ : J => (eye : Obs H)) = eye := by
  funext x y
  by_cases eq : x = y
  · simp [tens,eye,eq]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp eq
    rw [eye,ite_eq_right eq]
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem tens_single (x y : J → H) :
    tens (fun i => single (x i) (y i)) = single x y := by
  funext a b
  by_cases ok : a = x ∧ b = y
  · simp [tens,single,ok.1,ok.2]
  · obtain ⟨i,hi⟩ : ∃ i, ¬(a i = x i ∧ b i = y i) := by
      by_contra! h
      exact ok ⟨funext fun i => (h i).1,funext fun i => (h i).2⟩
    rw [single,ite_eq_right ok]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem tens_scaled (v : J → Obs H) (c : J → ℂ) :
    tens (fun i => scaled (c i) (v i)) = scaled (∏ i, c i) (tens v) := by
  funext x y
  simp only [tens,scaled,prod_mul_distrib]

section Products
variable [DecidableEq J] [Fintype H]

theorem sum_prod (f : J → H → H → ℂ) :
    (∑ x : J → H, ∑ y : J → H, ∏ i, f i (x i) (y i)) =
      ∏ i, ∑ a, ∑ b, f i a b := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  exact (Fintype.prod_sum (fun i b => f i (x i) b)).symm

theorem pull_tens (V : J → Code L H) (O : J → Obs H) :
    pull (tens V) (tens O) = tens (fun i => pull (V i) (O i)) := by
  funext a b
  simp only [pull,form,tens,map_prod,← prod_mul_distrib]
  exact sum_prod (fun i x y => conj (V i (a i) x) * V i (b i) y * O i x y)

theorem ortho_power {V : Code L H} {c : ℂ} (h : Ortho V c) :
    Ortho (power J V) (c ^ Fintype.card J) := by
  refine ⟨pow_ne_zero _ h.1,?_⟩
  rw [power,← tens_eye (J := J) (H := H),pull_tens]
  simp_rw [h.2]
  rw [tens_scaled (fun _ => eye) (fun _ => c),tens_eye]
  simp

theorem compose_tens (V : J → Code L H) (W : J → Code H U) :
    compose (tens V) (tens W) = tens (fun i => compose (V i) (W i)) := by
  funext a b
  simp only [compose,lift,tens,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => V i (a i) x * W i x (b i))).symm

end Products

/-- Linear closure of an explicitly specified set of tests. -/
inductive Span (P : Obs H → Prop) : Obs H → Prop
  | atom {O} : P O → Span P O
  | zero : Span P 0
  | add {O V} : Span P O → Span P V → Span P (O+V)
  | smul {O} (c : ℂ) : Span P O → Span P (scaled c O)

omit [Fintype J] in
theorem Span.mono {P Q : Obs H → Prop} {O : Obs H} (h : Span P O)
    (le : ∀ V, P V → Q V) : Span Q O := by
  induction h with
  | atom a => exact .atom (le _ a)
  | zero => exact .zero
  | add _ _ x y => exact .add x y
  | smul c _ x => exact .smul c x

theorem Span.sum {P : Obs H → Prop} (v : J → Obs H) (h : ∀ i, Span P (v i)) :
    Span P (∑ i, v i) := by
  suffices aux : ∀ S : Finset J, Span P (∑ i ∈ S, v i) from aux _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | insert a S ha ih => rw [sum_insert ha];exact .add (h _) ih

omit [Fintype J] in
theorem Span.equal [Fintype H] {P : Obs H → Prop} {O D B : Obs H} (h : Span P O)
    (eq : ∀ X, P X → pair D X = pair B X) : pair D O = pair B O := by
  induction h with
  | atom a => exact eq _ a
  | zero => simp [pair]
  | add _ _ x y => rw [pair_add,pair_add,x,y]
  | smul c _ x => rw [pair_scaled,pair_scaled,x]

variable [DecidableEq J]

theorem inserted (v : J → Obs H) (j : J) (M : Obs H) (x y : J → H) :
    tens (Function.update v j M) x y =
      M (x j) (y j) * ∏ i ∈ univ.erase j, v i (x i) (y i) := by
  rw [tens,← mul_prod_erase _ _ (mem_univ j),Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

def Products (P : J → Obs H → Prop) (O : Obs (J → H)) :=
  ∃ v : J → Obs H, (∀ j, P j (v j)) ∧ O = tens v

theorem tens_span {P : J → Obs H → Prop} (v : J → Obs H)
    (h : ∀ j, Span (P j) (v j)) : Span (Products P) (tens v) := by
  suffices gen : ∀ S : Finset J, ∀ w : J → Obs H, (∀ i, Span (P i) (w i)) →
      (∀ i, i ∉ S → P i (w i)) → Span (Products P) (tens w) from
    gen univ v h (fun i he => (he (mem_univ _)).elim)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro w _ ok
    exact .atom ⟨w,fun i => ok i (by simp),rfl⟩
  | insert j S _ ih =>
    intro w hw ok
    have put (M : Obs H) (hm : Span (P j) M) :
        Span (Products P) (tens (Function.update w j M)) := by
      induction hm with
      | atom a =>
        refine ih _ ?_ ?_
        · intro i
          by_cases he : i = j
          · rw [he,Function.update_self];exact .atom a
          · rw [Function.update_of_ne he];exact hw _
        · intro i hi
          by_cases he : i = j
          · subst i;rw [Function.update_self];exact a
          · rw [Function.update_of_ne he];exact ok i (by simp [he,hi])
      | zero =>
        rw [show tens (Function.update w j 0) = 0 by funext x y; simp [inserted]]
        exact .zero
      | @add A B _ _ a b =>
        rw [show tens (Function.update w j (A + B)) =
            tens (Function.update w j A) + tens (Function.update w j B) by
          funext x y; simp [inserted,add_mul]]
        exact .add a b
      | @smul A c _ a =>
        rw [show tens (Function.update w j (scaled c A)) =
            scaled c (tens (Function.update w j A)) by
          funext x y; simp [inserted,scaled,mul_assoc]]
        exact .smul c a
    simpa using put _ (hw j)

assert_kernel_only pull_tens
assert_kernel_only ortho_power
assert_kernel_only tens_span
end
end TetraStereo.Clar.Quantum
