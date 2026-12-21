module

public import TetraStereo.Combinatorics.UniversalMolClarAxes
public import TetraStereo.Combinatorics.UniversalMolClarLoopMass

@[expose] public section

/-! # Bipartite singlets in the original spin basis

Each matching carries a tensor product of normalized oriented dimers.
Grouping sites into matched pairs verifies common rotation invariance.
Complementing the right bits and extracting the left sign connects the
physical amplitudes to the stored-bit matching model.
-/
namespace TetraStereo.Clar.Bonds
open Finset Equiv Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I]

def groups (p : Perm I) : Bits I ≃ (I → Dimer.State) where
  toFun x i := Dimer.spin (x (.inl (p i))) (x (.inr i))
  invFun f := Sum.elim (fun j => f (p.symm j) false) (fun i => f i true)
  left_inv x := by
    funext j
    cases j with
    | inl j =>
      change x (.inl (p (p.symm j))) = x (.inl j)
      rw [p.apply_symm_apply]
    | inr j => rfl
  right_inv f := by
    funext i b
    cases b with
    | false =>
      change f (p.symm (p i)) false = f i false
      rw [p.symm_apply_apply]
    | true => rfl

def bond (p : Perm I) (x : Bits I) := tailKet I (groups p x)
def signed (x : Bits I) := ∏ i, if x (.inl i) then (-1:ℂ) else 1
def flipped (x : Bits I) : Bits I := Sum.elim (x ∘ Sum.inl) (fun i => !(x (.inr i)))

theorem sign_unit (x : Bits I) : conj (signed x) * signed x = 1 := by
  rw [signed,map_prod,← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  cases x (.inl i) <;> simp

theorem sign_real (x : Bits I) : conj (signed x) = signed x := by
  rw [signed,map_prod]
  exact prod_congr rfl fun _ _ => by split <;> simp

theorem sign_sq (x : Bits I) : Complex.normSq (signed x) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,sign_unit,Complex.ofReal_one]

theorem encoded (p : Perm I) (x : Bits I) :
    bond p x = Dimer.d ^ Fintype.card I * signed x *
      if fits p (flipped x) then 1 else 0 := by
  have hf (i) : Dimer.V () (groups p x i) =
      Dimer.d * (if x (.inl (p i)) then -1 else 1) *
        (if x (.inl (p i)) = !(x (.inr i)) then 1 else 0) := by
    cases l : x (.inl (p i)) <;> cases r : x (.inr i) <;>
      simp [Dimer.V,groups,Dimer.spin,l,r]
  have e : (∏ i, if x (.inl (p i)) = !(x (.inr i)) then (1:ℂ) else 0) =
      if fits p (flipped x) then 1 else 0 := by
    by_cases h : fits p (flipped x)
    · rw [ite_eq_left h]
      exact prod_eq_one fun i _ => ite_eq_left (h i)
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [bond,tailKet,power,tens,hf,prod_mul_distrib,prod_const,card_univ,e,signed]
  rw [Equiv.prod_comp p (fun i => if x (.inl i) then (-1:ℂ) else 1)]

theorem power_groups (p : Perm I) (U : Obs Bool) (x y : Bits I) :
    power (Sites I) U x y = power I (power Bool U) (groups p x) (groups p y) := by
  rw [power,tens,Fintype.prod_sum_type]
  rw [← Equiv.prod_comp p (fun i => U (x (.inl i)) (y (.inl i)))]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [groups,Dimer.spin,power,tens,mul_comm]

variable [DecidableEq I]

theorem bond_norm (p : Perm I) : form (bond p) (bond p) eye = 1 := by
  have h := tail_norm (D := I)
  rw [form_eye] at h ⊢
  rw [← Equiv.sum_comp (groups p)] at h
  exact h

theorem rotation (p : Perm I) {U : Obs Bool} (h : det U = 1) :
    lift (power (Sites I) U) (bond p) = bond p := by
  have e : compose (power I Dimer.V) (power I (power Bool U)) = power I Dimer.V := by
    rw [power,power,compose_tens]
    simp only [dimer_det h]
  have r : lift (power I (power Bool U)) (tailKet I) = tailKet I :=
    congrFun e (fun _ => ())
  funext y
  have at_y := congrFun r (groups p y)
  rw [lift,← Equiv.sum_comp (groups p)] at at_y
  simp only [lift,bond,power_groups p]
  exact at_y

assert_kernel_only encoded
assert_kernel_only bond_norm
assert_kernel_only rotation
end
end TetraStereo.Clar.Bonds
