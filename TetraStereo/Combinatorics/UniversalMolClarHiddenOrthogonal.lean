module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTensor

@[expose] public section

/-! # Orthonormality of the two physical singlets -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)

private def computational (_ : Sites I) (x b : Bool) : ℂ := if x = b then 1 else 0

omit [Fintype I] in
private theorem complete (i : Sites I) : Frame (computational i) := by
  intro a b
  cases a <;> cases b <;> simp [computational]

theorem Layout.branch_norm (b : Bool) :
    ∑ x, conj (l.branch b x) * l.branch b x = 1 := by
  rw [←parseval (gauge_frame complete),l.pair complete]
  exact prod_eq_one fun k _ => block_unit (l.head_frame complete k) b

theorem Layout.branch_orthogonal (h : 0 < n) :
    ∑ x, conj (l.branch false x) * l.branch true x = 0 := by
  rw [←parseval (gauge_frame complete),l.pair complete]
  exact prod_eq_zero (mem_univ (⟨0,h⟩ : Fin n)) (block_orthogonal (l.head_frame complete _))

theorem Layout.other (h : 0 < n) :
    ∑ x, conj (l.branch true x) * l.branch false x = 0 := by
  have e := congrArg (starRingEnd ℂ) (l.branch_orthogonal h)
  simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm] using e

def phase (b : Bool) : ℂ := if b then -1 else 1

omit [Fintype J] in
theorem Layout.cat_apply (b : Bool) (x) :
    l.cat b x = Dimer.d * (l.branch false x + phase b * l.branch true x) := by
  cases b <;> simp [cat,phase,sub_eq_add_neg]

theorem Layout.orthonormal (h : 0 < n) (b c : Bool) :
    ∑ x, conj (l.cat b x) * l.cat c x = if b = c then 1 else 0 := by
  let U := l.branch false
  let V := l.branch true
  have e (x) : conj (l.cat b x) * l.cat c x =
      (2:ℂ)⁻¹ * ((conj (U x) * U x + phase c * (conj (U x) * V x)) +
        (phase b * (conj (V x) * U x) + phase b * phase c * (conj (V x) * V x))) := by
    have real : conj (phase b) = phase b := by cases b <;> simp [phase]
    rw [l.cat_apply,l.cat_apply,←Dimer.d_sq]
    simp only [U,V,map_mul,map_add,real,Dimer.d_real]
    ring
  simp only [e,←mul_sum,sum_add_distrib,U,V,l.branch_norm,l.branch_orthogonal h,l.other h]
  cases b <;> cases c <;> norm_num [phase]

theorem Layout.energy (h : 0 < n) (b : Bool) :
    Quantum.energy (vector (l.cat b)) = 1 := by
  apply Complex.ofReal_injective
  simpa [Quantum.energy,vector,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
    using l.orthonormal h b b

assert_kernel_only Layout.orthonormal
assert_kernel_only Layout.energy

end
end TetraStereo.Clar.Hidden
