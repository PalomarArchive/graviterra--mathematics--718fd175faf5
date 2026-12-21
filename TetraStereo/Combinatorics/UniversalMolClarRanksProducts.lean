module

public import TetraStereo.Combinatorics.UniversalMolClarRanksLevels

@[expose] public section

/-! # Product observables with nonuniform local dimensions

Each factor has its own finite basis. Real coordinate selections
may use repeated labels and need not preserve normalization.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] {G L : J → Type*}

def product (V : ∀ j, Code (L j) (G j)) : Code (∀ j, L j) (∀ j, G j) :=
  fun x y => ∏ j, V j (x j) (y j)

theorem product_real {V : ∀ j, Code (L j) (G j)} (h : ∀ j, RealCode (V j)) :
    RealCode (product V) := by
  intro x y
  rw [product,map_prod]
  exact prod_congr rfl fun j _ => h j _ _

theorem product_eye (G : J → Type*) :
    product (fun j => (eye : Obs (G j))) = eye := by
  funext x y
  by_cases e : x = y
  · simp [product,e,eye]
  obtain ⟨j,n⟩ := Function.ne_iff.mp e
  rw [eye,ite_eq_right e]
  exact prod_eq_zero (mem_univ j) (ite_eq_right n)

variable [DecidableEq J] [∀ j, Fintype (G j)]

theorem product_pull (V : ∀ j, Code (L j) (G j)) (M : ∀ j, Obs (G j)) :
    pull (product V) (product M) = product (fun j => pull (V j) (M j)) := by
  funext x y
  simp only [pull,form,product,map_prod,← prod_mul_distrib]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  exact (Fintype.prod_sum (fun j b => conj (V j (x j) (a j)) * V j (y j) b * M j (a j) b)).symm

def extract (f : ∀ j, Bool → G j) (j : J) : Code (G j) Bool :=
  fun x b => if x = f j b then 1 else 0

def includePair (f : ∀ j, Bool → G j) (j : J) : Code Bool (G j) :=
  fun b x => if x = f j b then 1 else 0

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (G j)] in
theorem extract_real (f : ∀ j, Bool → G j) (j : J) : RealCode (extract f j) := by
  intro x b
  unfold extract
  split <;> simp

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (G j)] in
theorem include_real (f : ∀ j, Bool → G j) (j : J) : RealCode (includePair f j) := by
  intro b x
  exact extract_real f j x b

theorem include_ortho (f : ∀ j, Bool → G j) (inj : ∀ j, Function.Injective (f j)) :
    Ortho (product (includePair f)) 1 := by
  have e (j : J) : pull (includePair f j) eye = eye := by
    funext a b
    rw [pull,form_eye]
    simp [includePair,eye,apply_ite (starRingEnd ℂ),(inj j).eq_iff,eq_comm]
  refine ⟨one_ne_zero,?_⟩
  rw [← product_eye G,product_pull]
  simp only [e,product_eye]
  funext x y
  simp [scaled]

theorem extract_row {i : ℕ} (f : ∀ j, Bool → G j) (A : Ens (∀ j, G j) i)
    (x : Spin J) (a : Fin i) :
    encode (product (extract f)) A x a = A (fun j => f j (x j)) a := by
  let v (j : J) := f j (x j)
  rw [encode,lift,sum_eq_single_of_mem v (mem_univ _)]
  · simp [product,extract,v,Quantum.ket]
  · intro y _ n
    obtain ⟨j,hj⟩ := Function.ne_iff.mp n
    have z : product (extract f) y x = 0 := prod_eq_zero (mem_univ j) (ite_eq_right hj)
    rw [z,mul_zero]

assert_kernel_only product_pull
assert_kernel_only include_ortho
assert_kernel_only extract_row
end
end TetraStereo.Clar.Quantum.Ranks
