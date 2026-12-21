module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchSpin

@[expose] public section

/-! # Odd Pauli contractions have imaginary trace -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def invertM (A : Mat) : Mat := Matrix.of fun i j =>
  if i = j then conj (A (!i) (!j)) else -conj (A (!i) (!j))

theorem half_inverse (A : Mat) : half (invertM A) = half A := by
  simp [half,Matrix.trace,invertM,add_comm]

theorem inverse_mul (A B : Mat) : invertM (A*B) = invertM A * invertM B := by
  ext i j
  cases i <;> cases j <;> simp [invertM,Matrix.mul_apply] <;> ring

theorem inverse_spin (u : Dir) : invertM (S u) = -S u := by
  ext i j
  cases i <;> cases j <;> simp [invertM,S]
  ring

theorem half_triple (a b c : Dir) : half (S a * (S b * S c)) = 0 := by
  have h := half_inverse (S a * (S b * S c))
  simp only [inverse_mul,inverse_spin,neg_mul,neg_neg,mul_neg,half_neg] at h
  linarith only [h]

theorem half_five (a b c d e : Dir) :
    half (S a * (S b * (S c * (S d * S e)))) = 0 := by
  have h := half_inverse (S a * (S b * (S c * (S d * S e))))
  simp only [inverse_mul,inverse_spin,neg_mul,neg_neg,mul_neg,half_neg] at h
  linarith only [h]

assert_kernel_only half_triple
assert_kernel_only half_five

end
end TetraStereo.Clar.Affinity.Batch
