module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchOdd

@[expose] public section

/-! # Even Pauli contractions from the anticommutator -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem slide (u v : Dir) (M : Mat) :
    half (S u * (S v * M)) = 2*inner u v*half M - half (S u * (M*S v)) := by
  rw [←mul_assoc,spin_anti,sub_mul,smul_mul_assoc,one_mul,half_sub,half_smul,
    mul_assoc (S v),half_mul_comm (S v),mul_assoc (S u)]

def quartic (a b c d : Dir) :=
  inner a b * inner c d - inner a c * inner d b + inner a d * inner b c

def sextic (a b c d e f : Dir) :=
  inner a b * quartic c d e f - inner a c * quartic d e f b +
  inner a d * quartic e f b c - inner a e * quartic f b c d + inner a f * quartic b c d e

theorem half_four (a b c d : Dir) :
    half (S a * (S b * (S c * S d))) = quartic a b c d := by
  have u := slide a b (S c * S d)
  have v := slide a c (S d * S b)
  have w := slide a d (S b * S c)
  simp only [mul_assoc,half_pair] at u v w
  unfold quartic
  linarith only [u,v,w]

theorem half_six (a b c d e f : Dir) :
    half (S a * (S b * (S c * (S d * (S e * S f))))) = sextic a b c d e f := by
  have u := slide a b (S c * S d * S e * S f)
  have v := slide a c (S d * S e * S f * S b)
  have w := slide a d (S e * S f * S b * S c)
  have x := slide a e (S f * S b * S c * S d)
  have y := slide a f (S b * S c * S d * S e)
  simp only [mul_assoc,half_four] at u v w x y
  unfold sextic
  linarith only [u,v,w,x,y]

assert_kernel_only half_four
assert_kernel_only half_six

end
end TetraStereo.Clar.Affinity.Batch
