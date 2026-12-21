module

public import TetraStereo.Combinatorics.UniversalMolClarOrder

@[expose] public section

/-! # Two independent rank budgets

The second budget is the rank of the entrywise real part of the
density matrix in the distinguished basis. Its Gram factor consists of
the original ensemble and its conjugate, both scaled by 1/√2.
The competitor is always complex and unrestricted.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} {i j r s : ℕ}

def joined (A : Ens H i) (B : Ens H j) : Ens H (i+j) :=
  fun x k => Sum.elim (A x) (B x) (finSumFinEquiv.symm k)

theorem joined_gram (A : Ens H i) (B : Ens H j) :
    gram (joined A B) = gram A + gram B := by
  funext x y
  rw [gram,← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp only [joined,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,gram]

theorem gram_bar (A : Ens H i) (x y : H) :
    gram (conjugate A) x y = conj (gram A x y) := by simp [conjugate,gram,map_sum]

def realPart (A : Ens H i) : Ens H (i+i) := scale Dimer.d (joined A (conjugate A))

theorem realPart_pair (A : Ens H i) (x y : H) :
    gram (realPart A) x y = (gram A x y + gram (conjugate A) x y) / 2 := by
  rw [realPart,state_scale,scaled,joined_gram,Pi.add_apply,Pi.add_apply,Complex.normSq_eq_conj_mul_self,
    Dimer.d_real,Dimer.d_sq,div_eq_inv_mul]

theorem realPart_gram (A : Ens H i) (x y : H) :
    gram (realPart A) x y = ((gram A x y).re : ℂ) := by
  rw [realPart_pair,gram_bar,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

def RealDensity (A : Ens H i) := ∀ x y, conj (gram A x y) = gram A x y

def Budget (A : Ens H i) (r s : ℕ) := RankAtMost A r ∧ RankAtMost (realPart A) s

def RealBudget (A : Ens H i) (r : ℕ) := RankAtMost A r ∧ RealDensity A

variable {A : Ens H i} {B : Ens H j}

theorem real_iff : RealDensity A ↔ gram (conjugate A) = gram A := by
  simp only [RealDensity,funext_iff,gram_bar]

theorem real_iff_part : RealDensity A ↔ gram (realPart A) = gram A := by
  simp only [RealDensity,funext_iff,realPart_gram,Complex.conj_eq_iff_re]

theorem real_realPart (A : Ens H i) : RealDensity (realPart A) := by
  intro x y
  rw [realPart_gram,Complex.conj_ofReal]

theorem rank_self (A : Ens H i) : RankAtMost A i := ⟨i,le_rfl,A,rfl⟩

theorem rank_mono (h : RankAtMost A r) (le : r ≤ s) : RankAtMost A s := by
  obtain ⟨m,hm,w,e⟩ := h
  exact ⟨m,hm.trans le,w,e⟩

theorem rank_eq (e : gram A = gram B) (r : ℕ) : RankAtMost A r ↔ RankAtMost B r := by
  unfold RankAtMost
  simp only [e]

theorem part_eq (e : gram A = gram B) : gram (realPart A) = gram (realPart B) := by
  funext x y
  rw [realPart_gram,realPart_gram,e]

theorem budget_eq (e : gram A = gram B) (r s : ℕ) : Budget A r s ↔ Budget B r s := by
  rw [Budget,Budget,rank_eq e,rank_eq (part_eq e)]

theorem real_budget_eq (e : gram A = gram B) (r : ℕ) : RealBudget A r ↔ RealBudget B r := by
  rw [RealBudget,RealBudget,rank_eq e,real_iff_part,real_iff_part,part_eq e,e]

theorem RealBudget.both (h : RealBudget A r) : Budget A r r :=
  ⟨h.1,(rank_eq (real_iff_part.mp h.2) r).mpr h.1⟩

theorem Budget.auto (h : RankAtMost A r) : Budget A r (2*r) := by
  obtain ⟨m,hm,w,e⟩ := h
  apply (budget_eq e _ _).mpr
  exact ⟨rank_mono (rank_self w) hm,rank_mono (rank_self _) (by omega)⟩

theorem rank_scale (h : RankAtMost A r) (c : ℂ) : RankAtMost (scale c A) r := by
  obtain ⟨m,hm,w,e⟩ := h
  exact ⟨m,hm,scale c w,by rw [state_scale,state_scale,e]⟩

theorem part_scale (A : Ens H i) (c : ℂ) :
    gram (realPart (scale c A)) = gram (scale c (realPart A)) := by
  funext x y
  rw [realPart_gram,state_scale,state_scale,scaled,scaled,realPart_gram,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_mul]

theorem Budget.scale (h : Budget A r s) (c : ℂ) : Budget (Quantum.scale c A) r s :=
  ⟨rank_scale h.1 c,(rank_eq (part_scale A c) _).mpr (rank_scale h.2 c)⟩

theorem RealBudget.scale (h : RealBudget A r) (c : ℂ) : RealBudget (Quantum.scale c A) r := by
  refine ⟨rank_scale h.1 c,real_iff_part.mpr ?_⟩
  rw [part_scale,state_scale,state_scale,real_iff_part.mp h.2]

assert_kernel_only realPart_gram
assert_kernel_only RealBudget.both
assert_kernel_only Budget.auto
assert_kernel_only Budget.scale
assert_kernel_only RealBudget.scale
end
end TetraStereo.Clar.Quantum.Ranks
