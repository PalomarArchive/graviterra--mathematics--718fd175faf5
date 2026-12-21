module

public import TetraStereo.Combinatorics.UniversalMolClarPhysical

@[expose] public section

/-! # One common physical axis gives the logical real product tests

In the fixed code this is an equality of two experiments on arbitrary
ensembles, including singular states. No independence of double-dimer
columns and no lower bound on a probability is required.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {H G J U D : Type*} [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]
  [Fintype D] [DecidableEq D] {r s : ℕ}

def SameZ (A : Ens H r) (B : Ens H s) := ∀ x, gram A x x = gram B x x
def Diagonal (O : Obs H) := ∀ x y, x ≠ y → O x y = 0

theorem diagonal_eye : Diagonal (eye : Obs H) := fun _ _ h => ite_eq_right h

theorem SameZ.agree [Fintype H] {A : Ens H r} {B : Ens H s}
    (h : SameZ A B) {O} (p : Diagonal O) : read A O = read B O := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases e : x = y
  · rw [e,h]
  · rw [p x y e,mul_zero,mul_zero]

omit [DecidableEq J] in
theorem diagonal_tens {M : J → Obs H} (h : ∀ j, Diagonal (M j)) :
    Diagonal (tens M) := by
  intro x y ne
  obtain ⟨j,n⟩ := Function.ne_iff.mp ne
  exact prod_eq_zero (mem_univ j) (h j _ _ n)

theorem diagonal_tensor {M : Obs H} {N : Obs G} (h : Diagonal M) (g : Diagonal N) :
    Diagonal (tensor M N) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ ne
  change M x a * N y b = 0
  by_cases i : x = a
  · exact mul_eq_zero_of_right _ (g _ _ (fun e => ne (Prod.ext i e)))
  · exact mul_eq_zero_of_left (h _ _ i) _

omit [DecidableEq U] in
theorem diagonal_matrix {w : Word U} (h : ZWord w) : Diagonal (matrix w) := by
  apply diagonal_tens
  intro j x y ne
  rcases h j with e|e <;> simp [e,pauli,entry,ne]

omit [DecidableEq U] [DecidableEq J] in
theorem diagonal_measure {w : Tests J U} (h : ∀ j, ZWord (w j)) : Diagonal (measure w) :=
  diagonal_tens fun j => diagonal_matrix (h j)

omit [DecidableEq D] in
theorem gram_attach_diag (A : Ens H r) (x : H) (y : Frozen D) :
    gram (attach D A) (x,y) (x,y) =
      gram A x x * (conj (tailKet D y) * tailKet D y) := attached_gram ..

theorem single_pull (x : Ring.State) : Sym (pull Ring.V (single x x)) := by
  have e (a b) : pull Ring.V (single x x) a b = Ring.V a x * Ring.V b x := by
    simp [pull,form,single,ite_and,Ring.real_code]
  rw [Sym,e,e,mul_comm]

variable {A : Ens (Spin J) r} {B : Ens (Spin J) s}

theorem same_z_iff :
    SameZ (prepare D A) (prepare D B) ↔ ∀ w, RealWord w → table A w = table B w := by
  constructor
  · intro h
    apply recover_z Ring.reach_z
    intro w hw _
    have e := h.agree (diagonal_tensor (diagonal_measure hw) (diagonal_eye (H := Frozen D)))
    rwa [prepare,prepare,read_core,read_core] at e
  · intro h
    rintro ⟨x,y⟩
    rw [prepare,prepare,gram_attach_diag,gram_attach_diag]
    congr 1
    have e := sym_eq h (fun j => pull Ring.V (single (x j) (x j))) (fun j => single_pull _)
    rw [← pull_tens (fun _ => Ring.V) (fun j => single (x j) (x j)),
      tens_single,← compress,← compress,read,read,pair_single,pair_single] at e
    exact e

theorem same_chart_iff {v w : Spin J → ℂ} :
    SameZ (prepare D (vector v)) (prepare D (vector w)) ↔ Same (chart v) (chart w) := by
  rw [same_z_iff,grid_iff]
  simp only [read_vector,form_proj]
  rfl

theorem same_real_unique {v : Spin J → ℂ} (hv : RealVec v)
    (eq : SameZ (prepare D (vector v)) (prepare D B)) : gram (vector v) = gram B :=
  real_unique hv (same_z_iff.mp eq)

assert_kernel_only same_z_iff
assert_kernel_only same_chart_iff
assert_kernel_only same_real_unique
end
end TetraStereo.Clar.Quantum
