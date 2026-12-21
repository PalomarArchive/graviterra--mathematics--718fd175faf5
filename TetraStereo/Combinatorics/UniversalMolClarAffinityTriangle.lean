module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityFactor

@[expose] public section

/-! # A triangle estimate by two weighted Cauchy inequalities -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def profile (F : Site → Z → Bra) (i j : Site) (u : Z) :=
  ex (single F j) (fun v => dot F i j u v ^ 2)

theorem profile_ge (F : Site → Z → Bra) (i j : Site) (u : Z) : 0 ≤ profile F i j u :=
  ex_sq (fun _ => weight_ge _) _

theorem profile_moment (F : Site → Z → Bra) (i j : Site) :
    ex (single F i) (profile F i j) = moment F i j := by
  rw [←plain_sq F (i,j),plain_duo]
  rfl

theorem insert_bound (f : ∀ i, Frame (F i)) (i j k : Site) (u : Z) :
    ex (coupled F (j,k)) (fun y => dot F i j u y.1 * dot F i k u y.2) ≤
      Real.sqrt (moment F j k) * (Real.sqrt (profile F i j u) * Real.sqrt (profile F i k u)) := by
  rw [inserted F j k _ _ (single_dot f i k u)]
  apply (ex_cs (plain_ge F (j,k)) _ _).trans_eq
  simp only [mul_pow,plain_sq]
  rw [←Real.sqrt_mul (profile_ge F i j u),
    plain_factors F j k (fun v => dot F i j u v ^ 2) (fun w => dot F i k u w ^ 2)]
  rfl

theorem root_limit (F : Site → Z → Bra) (i j k : Site) :
    ex (single F i) (fun u =>
      Real.sqrt (profile F i j u) * Real.sqrt (profile F i k u)) ≤
    Real.sqrt (moment F i j) * Real.sqrt (moment F i k) := by
  have h := ex_cs (p := single F i) (fun _ => weight_ge _)
    (fun u => Real.sqrt (profile F i j u)) (fun u => Real.sqrt (profile F i k u))
  simp only [Real.sq_sqrt (profile_ge _ _ _ _),profile_moment] at h
  exact h

theorem triangle_bound (f : ∀ i, Frame (F i)) (i j k : Site) :
    duo (single F i) (coupled F (j,k))
      (fun u y => dot F i j u y.1 * dot F i k u y.2) ≤
      Real.sqrt (moment F j k) * (Real.sqrt (moment F i j) * Real.sqrt (moment F i k)) := by
  apply (ex_mono (p := single F i) (fun _ => weight_ge _) (insert_bound f i j k)).trans
  rw [ex_left]
  exact mul_le_mul_of_nonneg_left (root_limit F _ _ _) (Real.sqrt_nonneg _)

assert_kernel_only triangle_bound

end
end TetraStereo.Clar.Affinity.Cyclic
