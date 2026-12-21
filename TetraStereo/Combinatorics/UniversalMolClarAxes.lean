module

public import TetraStereo.Combinatorics.UniversalMolClarSinglets

@[expose] public section

/-! # From computational data to all common-axis correlations

Two explicit common SU(2) rotations turn the Z tests into the X
and Y tests. This implication requires rotation invariance on both
sides. Site-dependent changes of axis are not used here.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {J D U H G L T : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype U] [DecidableEq U] {r s : ℕ}

def rot (z : ℂ) : Obs Bool :=
  fun i j => if i = j then Dimer.d else if i then -conj z * Dimer.d else z * Dimer.d

theorem rotations (a : Letter) (h : a = X ∨ a = Y) :
    ∃ M : Obs Bool, det M = 1 ∧ Ortho M 1 ∧ pull M (pauli Z) = pauli a := by
  rcases h with rfl|rfl
  · refine ⟨rot (-1),?_,⟨one_ne_zero,?_⟩,?_⟩
    · norm_num [det,rot,Dimer.d_sq]
    · funext i j
      cases i <;> cases j <;> norm_num [pull,form,eye,rot,scaled,Dimer.d_sq]
    · funext i j
      cases i <;> cases j <;> norm_num [pull,form,pauli,entry,sign,rot,Dimer.d_sq]
  · have e : Dimer.d ^ 2 = (2 : ℂ)⁻¹ := by rw [pow_two,Dimer.d_sq]
    refine ⟨rot (-Complex.I),?_,⟨one_ne_zero,?_⟩,?_⟩
    · simp [det,rot];ring_nf;norm_num [e,Complex.I_sq]
    · funext i j
      cases i <;> cases j <;> simp [pull,form,eye,rot,scaled] <;>
        ring_nf <;> norm_num [e,Complex.I_sq]
    · funext i j
      cases i <;> cases j <;> simp [pull,form,pauli,entry,sign,rot] <;>
        ring_nf <;> norm_num [e,Complex.I_sq] <;> ring

theorem pull_tensor [Fintype G] [Fintype H] (V : Code L G) (W : Code T H)
    (M : Obs G) (N : Obs H) :
    pull (fun a b => V a.1 b.1 * W a.2 b.2 : Code (L × T) (G × H)) (tensor M N) =
      tensor (pull V M) (pull W N) := by
  funext ⟨x,y⟩ ⟨u,v⟩
  simp only [pull,form,tensor,Fintype.sum_prod_type,map_mul]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def Common (a : Letter) (w : Tests J U) := ∀ j i, w j i = one ∨ w j i = a
def diagonalize (w : Tests J U) : Tests J U := fun j i => if w j i = one then one else Z

omit [Fintype J] [Fintype U] [DecidableEq J] [DecidableEq U] in
theorem z_diagonal (w : Tests J U) : ∀ j, ZWord (diagonalize w j) := by
  intro j i
  unfold diagonalize
  split <;> simp

theorem rotate_measure {M : Obs Bool} {a : Letter}
    (o : Ortho M 1) (e : pull M (pauli Z) = pauli a) {w : Tests J U} (h : Common a w) :
    pull (power J (power U M)) (measure (diagonalize w)) = measure w := by
  simp only [power,measure,matrix,Function.comp_def,pull_tens]
  congr 1
  funext j
  congr 1
  funext i
  by_cases hi : w j i = one
  · simp [diagonalize,hi,o.2,show scaled 1 (eye : Obs Bool) = eye by funext x y;simp [scaled]]
  · rw [diagonalize,ite_eq_right hi,e,(h j i).resolve_left hi]

def AxisData (A : Ens (Lab J D) r) (B : Ens (Lab J D) s) :=
  ∀ (a : Letter) (w : Tests J Ring.Site) (u : Tests D Bool), Common a w → Common a u →
    read A (tensor (measure w) (measure u)) = read B (tensor (measure w) (measure u))

theorem Singlet.common {A : Ens (Lab J D) r} (h : Singlet A) {a : Letter} {w : Tests J Ring.Site}
    {u : Tests D Bool} (hw : Common a w) (hu : Common a u) (ax : a = X ∨ a = Y) :
    read A (tensor (measure (diagonalize w)) (measure (diagonalize u))) =
      read A (tensor (measure w) (measure u)) := by
  obtain ⟨M,m,o,e⟩ := rotations a ax
  conv_lhs => rw [← h M m o,compress]
  rw [rotate]
  have t := pull_tensor (power J (power Ring.Site M)) (power D (power Bool M))
    (measure (diagonalize w)) (measure (diagonalize u))
  rw [rotate_measure o e hw,rotate_measure o e hu] at t
  exact congrArg (read A) t

theorem all_axes {A : Ens (Lab J D) r} {B : Ens (Lab J D) s}
    (ha : Singlet A) (hb : Singlet B) (h : SameZ A B) : AxisData A B := by
  intro a w u hw hu
  by_cases ax : a = X ∨ a = Y
  · rw [← ha.common hw hu ax,← hb.common hw hu ax]
    exact h.agree (diagonal_tensor (diagonal_measure (z_diagonal w))
      (diagonal_measure (z_diagonal u)))
  · have z : a = one ∨ a = Z := by cases a <;> simp_all
    have hz (b : Letter) (he : b = one ∨ b = a) : b = one ∨ b = Z := by
      rcases he with h|rfl
      · exact Or.inl h
      · exact z
    exact h.agree (diagonal_tensor (diagonal_measure (fun j i => hz _ (hw j i)))
      (diagonal_measure (fun j i => hz _ (hu j i))))

assert_kernel_only rotations
assert_kernel_only all_axes
end
end TetraStereo.Clar.Quantum
