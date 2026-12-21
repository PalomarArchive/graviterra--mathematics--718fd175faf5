module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBlock

@[expose] public section

/-! # Two-site outcome probabilities of the two orthogonal hexagon states -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j : Site}

def law (F : Site → Z → Bra) (b : Bool) (z : Site → Z) : ℝ :=
  Complex.normSq (block F b z)

theorem law_total (f : ∀ k, Frame (F k)) (b : Bool) : ∑ z, law F b z = 1 := by
  apply Complex.ofReal_injective
  simp only [law,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,block_unit f,
    Complex.ofReal_one]

def rate (adj b : Bool) : ℝ :=
  if adj then (if b then 1/3 else 3/5) else (if b then -1/3 else 1/5)

def pairMass (F : Site → Z → Bra) (b : Bool) (i j : Site) (u v : Z) :=
  ∑ z ∈ event i j u v, law F b z

theorem pairMass_eq (f : ∀ k, Frame (F k)) (h : i ≠ j) (u v : Z) (b : Bool) :
    pairMass F b i j u v = weight (F i u) * weight (F j v) *
      (1 + rate (adjacent i j) b * inner (axis i (F i u)) (axis j (F j v))) := by
  let M (s t) := part i j u v (term F s) (term F t)
  have e : ((pairMass F b i j u v : ℝ) : ℂ) =
      if b then (12:ℂ)⁻¹ * ((M false false + M true true) - (M false true + M true false))
      else (20:ℂ)⁻¹ * ((M false false + M true true) + (M false true + M true false)) := by
    cases b <;> simp only [pairMass,law,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
      plus_square,minus_square,←mul_sum,sum_add_distrib,sum_sub_distrib,M,part,
      Bool.false_eq_true,ite_true,ite_false]
  apply Complex.ofReal_injective
  rw [e]
  simp only [M,term_self f h,term_cross f h _ _ (by decide : false ≠ true),
    term_cross f h _ _ (by decide : true ≠ false)]
  have r := no_both i j
  cases p : joined false i j
  · cases q : joined true i j <;> cases b <;>
      simp [rate,adjacent,p,q] <;> ring
  cases b <;> simp [rate,adjacent,p,r p] <;> ring

assert_kernel_only pairMass_eq

end
end TetraStereo.Clar.Affinity
