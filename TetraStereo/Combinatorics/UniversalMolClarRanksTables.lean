module

public import TetraStereo.Combinatorics.UniversalMolClarRanksReal
public import TetraStereo.Combinatorics.UniversalMolClarLoopAxes

@[expose] public section

/-! # The two rank budgets on Pauli tables

Conjugation acts by Y parity, so keeping only even-Y coordinates
computes the density of the real part. The compression rank condition
has a realization by an ensemble of exactly that many columns.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] {r s i j : ℕ} {T U : Table J}

def reflect (T : Table J) : Table J := fun w => (-1)^(yset w).card * T w
def evenTable (T : Table J) : Table J := fun w => if Even (yset w).card then T w else 0

theorem reflect_even (T : Table J) (w : Word J) (h : Even (yset w).card) :
    reflect T w = T w := by rw [reflect,h.neg_one_pow,one_mul]

theorem reflect_odd (T : Table J) (w : Word J) (h : Odd (yset w).card) :
    reflect T w = -T w := by rw [reflect,h.neg_one_pow,neg_one_mul]

@[simp] theorem reflect_twice (T : Table J) : reflect (reflect T) = T := by
  funext w
  rcases Nat.even_or_odd (yset w).card with e|e
  · rw [reflect_even _ _ e]
    exact reflect_even T w e
  rw [reflect_odd _ _ e,reflect_odd _ _ e,neg_neg]

theorem even_sum (T : Table J) : evenTable T + evenTable T = T + reflect T := by
  funext w
  simp only [Pi.add_apply,evenTable]
  rcases Nat.even_or_odd (yset w).card with e|e
  · rw [ite_eq_left e,reflect_even _ _ e]
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr e),reflect_odd _ _ e,add_neg_cancel,add_zero]

theorem reflect_fixed (T : Table J) : reflect T = T ↔ evenTable T = T := by
  have e (w) := congrFun (even_sum T) w
  simp only [Pi.add_apply] at e
  constructor <;> intro h <;> funext w <;> specialize e w <;> rw [h] at e <;> linarith

theorem even_table_fixed (T : Table J) : reflect (evenTable T) = evenTable T := by
  rw [reflect_fixed]
  funext w
  unfold evenTable
  split <;> rfl

variable [DecidableEq J]

def HasRank (T : Table J) (r : ℕ) := ∃ i ≤ r, RankBound T i
def Limits (T : Table J) (r s : ℕ) := HasRank T r ∧ HasRank (evenTable T) s
def RealLimit (T : Table J) (r : ℕ) := HasRank T r ∧ reflect T = T

theorem table_conjugate (A : Ens (Spin J) i) : table (conjugate A) = reflect (table A) := by
  funext w
  apply Complex.ofReal_injective
  rw [reflect,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
    moments,← Complex.conj_ofReal,moments]
  simp only [read,Quantum.pair,gram_bar,map_sum,map_mul,matrix_conj,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have e : (yset w).card = occurs Y w := rfl
  rw [e,← mul_assoc,mul_left_comm,← mul_assoc]
  rcases neg_one_pow_eq_or ℂ (occurs Y w) with a|a <;> rw [a] <;> ring

theorem table_part (A : Ens (Spin J) i) : table (realPart A) = evenTable (table A) := by
  have e := even_sum (table A)
  rw [← table_conjugate] at e
  funext w
  have h := congrFun e w
  simp only [Pi.add_apply] at h
  have m : read (realPart A) (matrix w) =
      (read A (matrix w) + read (conjugate A) (matrix w)) / 2 := by
    rw [realPart,read_scale,read,joined_gram]
    rw [Complex.normSq_eq_conj_mul_self,Dimer.d_real,Dimer.d_sq,div_eq_inv_mul]
    simp only [read,Quantum.pair,Pi.add_apply,add_mul,sum_add_distrib]
  apply Complex.ofReal_injective
  rw [moments,m,← moments,← moments]
  have k := congrArg Complex.ofReal h
  rw [Complex.ofReal_add,Complex.ofReal_add] at k
  linear_combination -k / 2

theorem table_rank (A : Ens (Spin J) i) : HasRank (table A) r ↔ RankAtMost A r := by
  simp only [HasRank,RankAtMost,rank_iff,tomography]
  exact ⟨fun ⟨m,h,B,e⟩ => ⟨m,h,B,e.symm⟩,fun ⟨m,h,B,e⟩ => ⟨m,h,B,e.symm⟩⟩

theorem table_limits (A : Ens (Spin J) i) : Limits (table A) r s ↔ Budget A r s := by
  rw [Limits,← table_part,table_rank,table_rank,Budget]

theorem table_real (A : Ens (Spin J) i) : RealLimit (table A) r ↔ RealBudget A r := by
  rw [RealLimit,table_rank,← table_conjugate,tomography,RealBudget,real_iff]

theorem reflect_rank (h : RankBound T i) : RankBound (reflect T) i := by
  obtain ⟨A,rfl⟩ := (rank_iff _).mp h
  rw [← table_conjugate]
  exact ensemble_rank _

theorem even_rank (h : RankBound T i) : RankBound (evenTable T) (i+i) := by
  obtain ⟨A,rfl⟩ := (rank_iff _).mp h
  rw [← table_part]
  exact ensemble_rank _

theorem HasRank.mono (h : HasRank T r) (e : r ≤ s) : HasRank T s := by
  obtain ⟨m,l,d⟩ := h
  exact ⟨m,l.trans e,d⟩

theorem RealLimit.both (h : RealLimit T r) : Limits T r r := by
  exact ⟨h.1,by rw [(reflect_fixed _).mp h.2];exact h.1⟩

assert_kernel_only table_conjugate
assert_kernel_only table_part
assert_kernel_only table_limits
assert_kernel_only table_real
end
end TetraStereo.Clar.Quantum.Ranks
