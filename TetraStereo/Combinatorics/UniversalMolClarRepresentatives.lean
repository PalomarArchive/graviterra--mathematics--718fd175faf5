module

public import TetraStereo.Combinatorics.UniversalMolClarRing

@[expose] public section

/-! # Constructing logical operators from two bonds and one triple

The representatives of all symmetric directions are diagonal in the
physical computational basis. This stronger statement is used when
only one common measurement axis is available.
-/
namespace TetraStereo.Clar.Quantum.Ring
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

def M (l : Fin 4) := pull V (matrix (sample l))

theorem id_rep : pauli one = scaled (1/8) (M 0) := by
  funext a b
  cases a <;> cases b <;>
    simp (config := { decide := true }) [scaled,eye,M,observed,adjust,iphase,expected,root_sq]
  norm_num

theorem z_rep : pauli Z = scaled (-7/64) (M 0) + scaled (-15/64) (M 1) := by
  funext a b
  cases a <;> cases b <;> simp (config := { decide := true })
    [scaled,M,observed,adjust,iphase,expected,root_sq,pauli,entry,sign] <;> norm_num

theorem x_rep : pauli X =
    scaled (-15/8 * root) (M 2 + scaled (7/8) (M 0 + M 1)) := by
  funext a b
  have e : root ^ 2 = (15 : ℂ)⁻¹ := by rw [pow_two,root_sq]
  cases a <;> cases b <;> simp (config := { decide := true })
    [scaled,M,observed,adjust,iphase,expected,root_sq,pauli,entry] <;>
    ring_nf <;> norm_num [e]

theorem y_rep : pauli Y = scaled (-15/8 * root) (M 3) := by
  funext a b
  have e : root ^ 2 = (15 : ℂ)⁻¹ := by rw [pow_two,root_sq]
  cases a <;> cases b <;> simp (config := { decide := true })
    [scaled,M,observed,adjust,iphase,expected,root_sq,pauli,entry,sign] <;>
    ring_nf <;> norm_num [e] <;> ring

theorem reach_z : ReachZ V := by
  intro a ha
  have diag (n : ℕ) (l : Fin 4) (hl : ZWord (sample l)) (bound : weight (sample l) ≤ n) :
      Span (fun O => ∃ w, ZWord w ∧ weight w ≤ n ∧ O = pull V (matrix w)) (M l) :=
    .atom ⟨sample l,hl,bound,rfl⟩
  have h0 := diag 0 0 (by unfold ZWord;decide +kernel) (by decide +kernel)
  have h := diag 2 0 (by unfold ZWord;decide +kernel) (by decide +kernel)
  have i := diag 2 1 (by unfold ZWord;decide +kernel) (by decide +kernel)
  have j := diag 2 2 (by unfold ZWord;decide +kernel) (by decide +kernel)
  cases a with
  | one => rw [id_rep];exact .smul _ h0
  | X => rw [x_rep];exact .smul _ (.add j (.smul _ (.add h i)))
  | Y => exact (ha rfl).elim
  | Z => rw [z_rep];exact .add (.smul _ h) (.smul _ i)

theorem reach : Reach V := by
  intro a
  by_cases ha : a = Y
  · subst a
    rw [y_rep]
    exact .smul _ (.atom ⟨sample 3,by decide +kernel,rfl⟩)
  · exact (reach_z a ha).mono fun _ ⟨w,_,hw,e⟩ => ⟨w,hw,e⟩

assert_kernel_only y_rep
assert_kernel_only reach_z
assert_kernel_only reach
end
end TetraStereo.Clar.Quantum.Ring
