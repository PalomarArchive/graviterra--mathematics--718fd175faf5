module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenGarble

@[expose] public section

/-! # Adaptive tests of a single binary experiment and exact simulation -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K L : Type*} [Fintype K] [Fintype L] {P Q : K → ℝ} {U V : L → ℝ} {r h g : ℝ} {k : ℕ} {x y : Result}

/-- Finite random decision trees with adaptive stopping and one available experiment.
A read costs one unit. Randomization has zero cost. -/
inductive Policy (P Q : K → ℝ) : ℕ → Result → Result → Prop
  | stop (k : ℕ) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      Policy P Q k ⟨p,0⟩ ⟨p,0⟩
  | random {k : ℕ} {S : Type} [Fintype S] (D : S → ℝ) (d : Distribution D)
      {A B : S → Result} (next : ∀ z, Policy P Q k (A z) (B z)) :
      Policy P Q k (mix D A 0) (mix D B 0)
  | read {k : ℕ} {A B : K → Result} (next : ∀ z, Policy P Q k (A z) (B z)) :
      Policy P Q (k+1) (mix P A 1) (mix Q B 1)

theorem Policy.any_random (D : L → ℝ) (d : Distribution D)
    {A B : L → Result} (next : ∀ z, Policy P Q k (A z) (B z)) :
    Policy P Q k (mix D A 0) (mix D B 0) := by
  let e := (Fintype.equivFin L).symm
  have f : Distribution (D ∘ e) :=
    ⟨fun i => d.1 (e i),(Equiv.sum_comp e D).trans d.2⟩
  have a (T : L → Result) : mix (D ∘ e) (T ∘ e) 0 = mix D T 0 := by
    have g (t : Result → ℝ) : ∑ z, D (e z) * t (T (e z)) = ∑ z, D z * t (T z) :=
      Equiv.sum_comp e (fun z => D z * t (T z))
    simp only [mix,average,Function.comp_apply,g Result.accept,g Result.copies]
  rw [←a A,←a B]
  exact .random _ f (fun i => next (e i))

theorem sampled {F : K → L → ℝ} (p : ∀ y, U y = ∑ x, P x * F x y)
    (T : L → Result) :
    mix U T 1 = mix P (fun x => mix (F x) T 0) 1 := by
  have a (b : L → ℝ) : average U b = average P (fun x => average (F x) b) := by
    simp only [average,p,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [mix,Nat.cast_zero,zero_add]
  rw [a,a (fun z => (T z).copies)]

theorem Policy.simulate (e : Garble P Q U V)
    {A B : L → Result} (next : ∀ z, Policy P Q k (A z) (B z)) :
    Policy P Q (k+1) (mix U A 1) (mix V B 1) := by
  obtain ⟨F,f,a,b⟩ := e
  rw [sampled a,sampled b]
  exact .read fun z => .any_random _ (f z) next

theorem Policy.transfer (e : Garble P Q U V) (t : Policy U V k x y) : Policy P Q k x y := by
  induction t with
  | stop k p lo hi => exact .stop k p lo hi
  | random D d _ ih => exact .random D d ih
  | read _ ih => exact .simulate e ih

assert_kernel_only Policy.transfer

end
end TetraStereo.Clar.Hidden
