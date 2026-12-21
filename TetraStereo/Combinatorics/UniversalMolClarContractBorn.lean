module

public import TetraStereo.Combinatorics.UniversalMolClarContractCube

@[expose] public section

/-! # Product probabilities of arbitrary ensembles -/
namespace TetraStereo.Clar.Product
open Finset MvPolynomial Stripe
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {E : I → I → Prop}
  {W : Row (Sites I)} {p : Poly (Sites I)} {A : J → Poly (Sites I)}

def probability (W : Row (Sites I)) : Poly (Sites I) →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((intensity W).restrictScalars ℝ)

theorem dot_bar (h : IsReal W) (p : Poly (Sites I)) :
    dot W (fun z => eval (pt z) (bar p)) = conj (dot W (fun z => eval (pt z) p)) := by
  unfold IsReal at h
  simp only [dot,map_sum,map_mul,map_prod,h,evalBar (realGrid (point_grid _))]

theorem pure (h : IsReal W) (t : Thin p) :
    intensity W (normSq p) = (Complex.normSq (dot W (fun z => eval (pt z) p)) : ℂ) := by
  rw [normSq,cross W t (by simpa [Thin] using t),dot_bar h,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem ensemble (h : IsReal W) (t : ∀ j, Thin (A j)) :
    intensity W (raw A) = (∑ j, Complex.normSq (dot W (fun z => eval (pt z) (A j))) : ℝ) := by
  simp only [raw,Columns.intensity,map_one,one_mul,map_sum,Complex.ofReal_sum,pure h (t _)]

theorem born (h : IsReal W) (t : ∀ j, Thin (A j)) :
    probability W (raw A) = ∑ j, Complex.normSq (dot W (fun z => eval (pt z) (A j))) := by
  change (intensity W (raw A)).re = _
  rw [ensemble h t,Complex.ofReal_re]

theorem exact_value (h : IsReal W) (k : PhysicalData E p) :
    (probability W p : ℂ) = intensity W p := by
  obtain ⟨J,_,A,m,_,rfl⟩ := k
  have th := fun j => Columns.thin (m j)
  rw [born h th,ensemble h th]

def multiply (a : Sites I → ℂ) (W : Row (Sites I)) : Row (Sites I) :=
  fun i b => a i * W i b

theorem scaled (a : Sites I → ℂ) (W : Row (Sites I)) (f : Bits I → ℂ) :
    dot (multiply a W) f = (∏ i, a i) * dot W f := by
  simp only [dot,multiply,prod_mul_distrib,mul_sum,mul_assoc]

assert_kernel_only born
assert_kernel_only exact_value
end
end TetraStereo.Clar.Product
