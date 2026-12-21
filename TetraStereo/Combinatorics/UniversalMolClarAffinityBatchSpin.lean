module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityCyclic

@[expose] public section

/-! # A six-spin measurement in Pauli coordinates -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

abbrev Mat := Matrix Bool Bool ℂ

def S (u : Dir) : Mat := Matrix.of fun i j =>
  if i then if j then -(u.z : ℂ) else ↑u.x + ↑u.y * Complex.I
  else if j then ↑u.x - ↑u.y * Complex.I else ↑u.z

def half (A : Mat) := A.trace.re / 2

theorem half_mul_comm (A B : Mat) : half (A*B) = half (B*A) := by
  rw [half,Matrix.trace_mul_comm]; rfl

theorem half_add (A B : Mat) : half (A+B) = half A + half B := by
  simp only [half,Matrix.trace_add,Complex.add_re,add_div]

theorem half_sub (A B : Mat) : half (A-B) = half A - half B := by
  simp only [half,Matrix.trace_sub,Complex.sub_re,sub_div]

theorem half_neg (A : Mat) : half (-A) = - half A := by
  simp only [half,Matrix.trace_neg,Complex.neg_re,neg_div]

theorem half_smul (t : ℝ) (A : Mat) : half (t • A) = t * half A := by
  simp [half,Matrix.trace_smul,Complex.real_smul]
  ring

theorem half_one : half 1 = 1 := by
  simp [half,Matrix.trace]

theorem half_single (u : Dir) : half (S u) = 0 := by
  simp [half,Matrix.trace,S]

theorem half_pair (u v : Dir) : half (S u * S v) = inner u v := by
  simp [half,Matrix.trace,Matrix.mul_apply,S,inner]
  ring

theorem spin_anti (u v : Dir) :
    S u * S v = (2 * inner u v) • (1 : Mat) - S v * S u := by
  ext i j
  apply Complex.ext <;> cases i <;> cases j <;>
    simp [S,Matrix.mul_apply,inner,Complex.real_smul] <;> ring

assert_kernel_only half_pair
assert_kernel_only spin_anti

end
end TetraStereo.Clar.Affinity.Batch
