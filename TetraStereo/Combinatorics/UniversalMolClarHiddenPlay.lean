module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSignal

@[expose] public section

/-! # A repeated-basis test with a finite-sample affinity guarantee -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

theorem geom_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    geom (a*x) (b*y) = geom a b * geom x y := by
  simp only [geom,Real.sqrt_mul ha,Real.sqrt_mul hb]
  ring

theorem constant_cost {K : Type*} [Fintype K] {P : K → ℝ}
    {A : K → Result} (p : Distribution P) (f : ∀ z, (A z).copies = (k:ℝ)) :
    (mix P A 1).copies = ((k+1:ℕ) : ℝ) := by
  simp [mix,average,f,←sum_mul,p.2,add_comm]

/-- Exactly k repetitions of the specified basis, with a decision at the end. -/
inductive Repeat (W : Bits I → Product.Row (Sites I)) (v w : Bits I → ℂ) :
    ℕ → Result → Result → Prop
  | stop (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) : Repeat W v w 0 ⟨u,0⟩ ⟨u,0⟩
  | more {k : ℕ} {A B : Bits I → Result} (next : ∀ z, Repeat W v w k (A z) (B z)) :
      Repeat W v w (k+1) (mix (seen W v) A 1) (mix (seen W w) B 1)

theorem Repeat.plan {W : Bits I → Product.Row (Sites I)} (p : Permit E m W)
    (t : Repeat W v w k x y) : Plan E m v w k x y := by
  induction t with
  | stop u lo hi => exact .stop 0 u lo hi
  | more _ ih => exact .basis W p ih

/-- A deterministic terminal decision after k repetitions of a single setting.
The continuation compares likelihoods with weights a and b. -/
theorem play {W : Bits I → Product.Row (Sites I)} (perm : Product.Basis W)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x y, Repeat W v w k x y ∧ x.copies = (k:ℝ) ∧ y.copies = (k:ℝ) ∧
      a * (1-x.accept) + b * y.accept ≤ geom a b * affinity (seen W v) (seen W w)^k := by
  induction k generalizing a b with
  | zero =>
    rcases le_total a b with u|u
    · refine ⟨_,_,.stop 0 le_rfl zero_le_one,by simp,by simp,?_⟩
      simp only [pow_zero,mul_zero,sub_zero,mul_one,add_zero]
      exact (Real.mul_self_sqrt ha).ge.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt u) (Real.sqrt_nonneg _))
    refine ⟨_,_,.stop 1 zero_le_one le_rfl,by simp,by simp,?_⟩
    simp only [pow_zero,mul_zero,sub_self,mul_one,zero_add]
    exact (Real.mul_self_sqrt hb).ge.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt u) (Real.sqrt_nonneg _))
  | succ k ih =>
    let P := seen W v
    let Q := seen W w
    have p : Distribution P := seen_dist perm hv
    have q : Distribution Q := seen_dist perm hw
    choose A B t f g h using fun z => ih (a * P z) (b * Q z)
      (mul_nonneg ha (p.1 z)) (mul_nonneg hb (q.1 z))
    refine ⟨_,_,.more t,constant_cost p f,constant_cost q g,?_⟩
    let r := affinity P Q
    have e (z) : a * (P z * (1-(A z).accept)) + b * (Q z * (B z).accept) ≤
        geom a b * (geom (P z) (Q z) * r^k) := by
      simpa only [geom_mul ha hb,mul_assoc,r] using h z
    have m := sum_le_sum (s := univ) fun z _ => e z
    rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←sum_mul] at m
    simp only [mul_sub,mul_one,sum_sub_distrib,p.2] at m
    rw [pow_succ',mul_sub,mul_one]
    exact m

assert_kernel_only play

end
end TetraStereo.Clar.Hidden
