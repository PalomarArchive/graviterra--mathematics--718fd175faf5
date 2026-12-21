module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTerms

@[expose] public section

/-! # Two-site singlet measurement factors in Bloch coordinates -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

/-- The Bell convention conjugates the Bloch coordinates on one sublattice. -/
def axis (i : Site) (a : Bra) : Dir := if isLeft i then mirrored a else direction a

theorem axis_le (i : Site) (a : Bra) : inner (axis i a) (axis i a) ≤ 1 := by
  unfold axis
  split
  · exact normal_le a
  exact direction_le a

theorem axis_weighted (i : Site) (a : Bra) :
    weight a * inner (axis i a) (axis i a) = weight a := by
  unfold axis
  split
  · exact normal_weighted a
  exact weighted a

theorem axis_balance {Z : Type*} [Fintype Z] {f : Z → Bra}
    (h : Balanced f) (i : Site) (u : Dir) :
    ∑ z, weight (f z) * inner (axis i (f z)) u ^ 3 = 0 := by
  cases e : isLeft i
  · simpa only [axis,e,Bool.false_eq_true,ite_false] using h u
  simpa only [axis,e,ite_true] using h.reflected u

theorem compressed_same (a b : Bra) :
    compress a b same = ((4 * weight a * weight b : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [compress,same,Fintype.sum_prod_type,entry,weight,Complex.normSq_apply] <;> ring

theorem compressed_exchange (a b : Bra) :
    compress a b exchange = ((2 * (weight a * weight b + inner (raw a) (raw b)) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [compress,exchange,Fintype.sum_prod_type,entry,inner,raw,weight,
      Complex.normSq_apply] <;> ring

theorem compressed_tie (a b : Bra) :
    compress a b tie = ((2 * (weight a * weight b + inner (reflect (raw a)) (raw b)) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [compress,tie,Fintype.sum_prod_type,entry,inner,reflect,raw,weight,
      Complex.normSq_apply] <;> ring

theorem compressed_mul (a b : Bra) (n : ℕ) (K : Quad → ℕ) :
    compress a b (fun r => n * K r) = n * compress a b K := by
  simp only [compress,mul_sum,Nat.cast_mul,mul_assoc]

theorem mixed_inner (i j : Site) (a b : Bra) :
    weight a * weight b * inner (axis i a) (axis j b) =
      if isLeft i = isLeft j then inner (raw a) (raw b) else inner (reflect (raw a)) (raw b) := by
  unfold axis
  cases p : isLeft i <;> cases q : isLeft j <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,mirrored,reflect,inner] <;>
    rw [←(scales a).1,←(scales a).2.1,←(scales a).2.2,
      ←(scales b).1,←(scales b).2.1,←(scales b).2.2] <;> ring

assert_kernel_only compressed_exchange
assert_kernel_only compressed_tie

end
end TetraStereo.Clar.Affinity
