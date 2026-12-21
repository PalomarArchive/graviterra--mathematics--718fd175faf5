module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTensor
public import TetraStereo.Combinatorics.UniversalMolClarAffinityGap

@[expose] public section

/-! # An exponential product-affinity bound for every layout -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Z → Bra}

theorem residue_total {A : Bool → Z → Bra} (a : ∀ i, Frame (A i)) :
    ∑ z, ‖residue A z‖ * ‖residue A z‖ = 1 := by
  apply Complex.ofReal_injective
  simp only [←sq,←Complex.normSq_eq_norm_sq,Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self,residue_unit a,Complex.ofReal_one]

theorem Layout.overlap_product (f : ∀ i, Frame (F i)) :
    (∑ z, ‖observed (gauge F) (l.branch false) z‖ * ‖observed (gauge F) (l.branch true) z‖) =
      ∏ k, overlap ((l.groups F).1 k) := by
  let T := fun k z => ‖block ((l.groups F).1 k) false z‖ * ‖block ((l.groups F).1 k) true z‖
  let U := fun j z => ‖residue ((l.groups F).2 j) z‖ * ‖residue ((l.groups F).2 j) z‖
  have r (j) : ∑ z, U j z = 1 := residue_total (l.tail_frame f j)
  have p := l.total T U
  simp only [r,prod_const_one,mul_one] at p
  apply Eq.trans _ p
  refine sum_congr rfl fun z _ => ?_
  simp only [l.factor,norm_mul,norm_prod,T,U,prod_mul_distrib]
  ring

theorem Layout.exponential (f : ∀ i, Frame (F i)) (b : Bool)
    (bal : b = true → ∀ i, Balanced (F i)) :
    (∑ z, ‖observed (gauge F) (l.branch false) z‖ * ‖observed (gauge F) (l.branch true) z‖) ≤
      base b ^ n := by
  rw [l.overlap_product f]
  have e (k : Fin n) : overlap ((l.groups F).1 k) ≤ base b :=
    gap (l.head_frame f k) b fun t i => bal t (l.sites (.inl (k,i)))
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := (univ : Finset (Fin n)))
      (fun k _ => overlap_ge ((l.groups F).1 k)) (fun k _ => e k)

assert_kernel_only Layout.overlap_product
assert_kernel_only Layout.exponential

end
end TetraStereo.Clar.Hidden
