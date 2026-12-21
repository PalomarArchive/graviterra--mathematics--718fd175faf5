module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCommonMass

@[expose] public section

/-! # Closed form for the overlap of the two binomial branch laws -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

def trialsAt (r b : Bool) (i j : ℕ) : ℝ :=
  (high r b)^i * (1-high r b)^j

def binMin (r : Bool) (a b : ℝ) (i j : ℕ) : ℝ :=
  min (a * trialsAt r false i j) (b * trialsAt r true i j)

theorem mass_formula (r : Bool) (n : ℕ) (a b : ℝ) :
    (∑ c : Fin n → Bool, min (a * trials r false c) (b * trials r true c)) =
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * binMin r a b i (n-i) := by
  induction n generalizing a b with
  | zero => simp [trials,binMin,trialsAt]
  | succ n ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
      Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_choose_succ_mul (binMin r a b)]
    have w (v d : Bool) (c : Fin n → Bool) :
        trials r v (Fin.cons (α:= fun _ => Bool) d c) = flipLaw r v d * trials r v c := by
      rw [trials,Fin.prod_univ_succ]
      simp [trials]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,w,←mul_assoc,ih]
    rw [add_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have s : n+1-i = n-i+1 := by have := mem_range.mp hi; omega
      rw [s]
      simp only [binMin,trialsAt,pow_succ,flipLaw,Bool.false_eq_true,ite_false]
      congr 2 <;> ring
    refine sum_congr rfl fun i _ => ?_
    simp only [binMin,trialsAt,pow_succ,flipLaw,ite_true]
    congr 2 <;> ring

theorem branchMass_binomial (r : Bool) (n : ℕ) :
    branchMass r n = ∑ i ∈ range (n+1), (n.choose i : ℝ) *
      min (trialsAt r false i (n-i)) (trialsAt r true i (n-i)) := by
  simpa only [one_mul,binMin,branchMass] using mass_formula r n 1 1

assert_kernel_only branchMass_binomial

end
end TetraStereo.Clar.Hidden
