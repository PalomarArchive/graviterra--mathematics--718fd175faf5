module

public import TetraStereo.Combinatorics.UniversalMolClarRanksLogical

@[expose] public section

/-! # The budgets survive a real fixed-cover encoding

The six-spin code and every attached singlet are real. The maps
preserve both Gram ranks and commute with taking the real part.
The ambient rank hypotheses have independent witnesses.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J D H G : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  {k i j r s : ℕ}

omit [DecidableEq D] in
theorem prepare_scale (A : Ens (Spin J) i) (c : ℂ) :
    prepare D (scale c A) = scale c (prepare D A) := by
  rw [prepare,encode_scale,prepare]
  funext x a
  simp only [attach,scale,mul_assoc]

omit [DecidableEq D] in
theorem prepare_real (A : Ens (Spin J) i) :
    prepare D (conjugate A) = conjugate (prepare D A) := by
  have e (x : Frozen D) : conj (tailKet D x) = tailKet D x := by
    simp only [tailKet,power,tens,map_prod]
    exact prod_congr rfl fun d _ => by unfold Dimer.V;split_ifs <;> simp
  funext x a
  simp only [prepare,conjugate,attach,encode,lift,Quantum.ket,map_mul,map_sum,e]
  simp only [power,tens,map_prod,Ring.real_code]

omit [DecidableEq D] in
theorem prepare_joined (A : Ens (Spin J) i) (B : Ens (Spin J) j) :
    prepare D (joined A B) = joined (prepare D A) (prepare D B) := by
  funext x a
  simp only [joined,prepare,attach,encode,lift,Quantum.ket]
  cases finSumFinEquiv.symm a <;> rfl

omit [DecidableEq D] in
theorem prepare_part (A : Ens (Spin J) i) :
    prepare D (realPart A) = realPart (prepare D A) := by
  rw [realPart,prepare_scale,prepare_joined,prepare_real,realPart]

theorem rank_prepare (A : Ens (Spin J) i) (r : ℕ) :
    RankAtMost (prepare D A) r ↔ RankAtMost A r := by
  constructor
  · rintro ⟨m,le,B,h⟩
    have eq : Physical 2 (prepare D A) B := fun _ _ _ => by rw [read,read,h]
    obtain ⟨Y,rfl⟩ := full_capture (le_refl 2) eq
    exact ⟨m,le,Y,(prepare_inj ..).mp h⟩
  rintro ⟨m,le,Y,h⟩
  exact ⟨m,le,prepare D Y,(prepare_inj ..).mpr h⟩

theorem budget_prepare (A : Ens (Spin J) i) (r s : ℕ) :
    Budget (prepare D A) r s ↔ Budget A r s := by
  rw [Budget,Budget,← prepare_part,rank_prepare,rank_prepare]

theorem real_budget_prepare (A : Ens (Spin J) i) (r : ℕ) :
    RealBudget (prepare D A) r ↔ RealBudget A r := by
  rw [RealBudget,RealBudget,rank_prepare,real_iff,real_iff,← prepare_real,prepare_inj]

omit [DecidableEq D] in
theorem on_cover_scale (A : Ens (Spin (Fin k)) i) (c : ℂ) :
    OnCover (scale c (prepare D A)) := ⟨i,scale c A,by rw [prepare_scale]⟩

assert_kernel_only prepare_part
assert_kernel_only rank_prepare
assert_kernel_only budget_prepare
assert_kernel_only real_budget_prepare
end
end TetraStereo.Clar.Quantum.Ranks
