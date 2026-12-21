module

public import TetraStereo.Combinatorics.UniversalMolClarTwinBasis

@[expose] public section

/-! # Physical signs and independent intensity columns -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product MvPolynomial Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

def physical (t : ℝ) (c : Chart E) (z : Bits I) := lab (basis t c z)

theorem lab_right (t : ℝ) (c : Chart E) (z : Bits I) (i : I) (b : Bool) :
    physical t c z (.inr i) b = delta (!z (.inr i)) b := by
  cases p : z (.inr i) <;> cases b <;>
    simp [physical,lab,basis,multiply,factor,vector,delta,p]

theorem lab_computational (t : ℝ) (z : Bits I) (j : I) (tag : Stripe.tag c j = true)
    (b : Bool) : physical t c z (.inl j) b =
      (if z (.inl j) then -1 else 1) * delta (z (.inl j)) b := by
  cases p : z (.inl j) <;> cases b <;>
    simp [physical,lab,basis,multiply,factor,vector,delta,p,tag]

/-- The two normalized physical bra rows are (1,−t) and (t,1).
At t = 1 false means X-minus, true means X-plus. -/
theorem lab_tilted (t : ℝ) (z : Bits I) (j : I) (tag : Stripe.tag c j = false)
    (b : Bool) : physical t c z (.inl j) b =
      unit t * (if z (.inl j) then (if b then 1 else t) else (if b then -t else 1)) := by
  cases p : z (.inl j) <;> cases b <;>
    simp [physical,lab,basis,multiply,factor,vector,tilted,p,tag]

variable [Fintype I]

theorem contract (ht : t ≠ 0) (c : Chart E) (z : Bits I) (P : Perm I) :
    dot (vector t c z) (fun x => eval (pt x) (dimer P)) =
      Oblique.pattern (links (nontrivial t ht) c z) P := by
  simp only [eval_dimer,fit_dot,amplitude,Oblique.pattern]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (z (.inr i)) (mem_univ _)]
  · cases k : Stripe.tag c (P i) <;>
      simp [vector,delta,links,k,nontrivial]
  intro b _ ne
  simp [vector,delta,ne]

theorem intensity_term (ht : t ≠ 0) (c : Chart E) (z : Bits I) (d : Double E) :
    Product.intensity (basis t c z) (column d) =
      (∏ i, factor t c i)^2 * raw (nontrivial t ht) c z d := by
  rw [column,cross _ (thin_dimer _) (thin_dimer _),basis,scaled,scaled,
    contract ht,contract ht,raw,Oblique.terms]
  ring

theorem intensity_full (ht : t ≠ 0) (c : Chart E) (A : Double E → ℂ)
    (h : ∀ z, ∑ d, A d * Product.intensity (basis t c z) (column d) = 0) :
    ∀ d, A d = 0 := by
  apply full (nontrivial t ht) c
  intro z
  have n : (∏ i, factor t c i)^2 ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => factor_ne t c i)
  apply mul_left_cancel₀ n
  rw [mul_zero,←h z,mul_sum]
  exact sum_congr rfl fun d _ => by rw [intensity_term ht,mul_left_comm]

assert_kernel_only lab_right
assert_kernel_only lab_computational
assert_kernel_only lab_tilted
assert_kernel_only intensity_full
end
end TetraStereo.Clar.Twin
