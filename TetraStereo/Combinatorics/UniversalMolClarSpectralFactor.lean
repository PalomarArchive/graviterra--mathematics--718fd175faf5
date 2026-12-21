module

public import TetraStereo.Combinatorics.UniversalMolClarSpectralGram

@[expose] public section

/-! # Positive factors and ordinary matrix rank

Restrict the spectral square root to supported eigenvalues, including
the case of empty support. Zero columns permit arbitrary larger
factor widths.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H : Type*} [Fintype H] {i r : ℕ} {M : Matrix H H ℂ}

/-- Hermitian spectral synthesis in entrywise form. -/
def weighted (U : Matrix H H ℂ) (f : H → ℝ) : Matrix H H ℂ :=
  Matrix.of fun x y => ∑ z, U x z * (f z : ℂ) * conj (U y z)

theorem spectral [DecidableEq H] (h : M.IsHermitian) :
    M = weighted h.eigenvectorUnitary h.eigenvalues := by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  ext x y
  rw [Matrix.mul_apply]
  simp only [weighted,Matrix.of_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Function.comp_apply, starRingEnd_apply]
  rfl

theorem factor (U : Matrix H H ℂ) (f : H → ℝ) (p : H → Prop) [DecidablePred p]
    (h : ∀ z, 0 ≤ f z) (e : ∀ z, ¬p z → f z = 0) :
    ∃ A : Ens H (Fintype.card {z // p z}), weighted U f = density A := by
  let q := Fintype.equivFin {z // p z}
  refine ⟨fun x i => U x (q.symm i).val * (Real.sqrt (f (q.symm i).val) : ℂ), ?_⟩
  ext x y
  let g := fun z => U x z * (f z : ℂ) * conj (U y z)
  have hz : ∑ z : {z // ¬ p z}, g z.val = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    simp [g,e z z.property]
  rw [weighted,Matrix.of_apply,density_apply,gram,← Equiv.sum_comp q]
  change ∑ z, g z = _
  rw [← Fintype.sum_subtype_add_sum_subtype p g,hz,add_zero]
  apply sum_congr rfl
  intro z _
  have sq : ((Real.sqrt (f z.val) : ℂ) * (Real.sqrt (f z.val) : ℂ)) = f z.val := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (h z.val)]
  simp only [g,Equiv.symm_apply_apply,map_mul,Complex.conj_ofReal]
  conv_lhs => rw [← sq]
  ring

theorem positive_factor (h : M.PosSemidef) : ∃ A : Ens H M.rank, M = density A := by
  rw [h.isHermitian.rank_eq_card_non_zero_eigs]
  obtain ⟨A,a⟩ := factor h.isHermitian.eigenvectorUnitary h.isHermitian.eigenvalues
    (fun z => h.isHermitian.eigenvalues z ≠ 0) h.eigenvalues_nonneg (fun _ => not_ne_iff.mp)
  exact ⟨A,(spectral h.isHermitian).trans a⟩

omit [Fintype H] in
theorem pad (A : Ens H i) (le : i ≤ r) : ∃ B : Ens H r, density A = density B := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨Ranks.joined A (0 : Ens H j),density_eq_iff.mpr ?_⟩
  rw [Ranks.joined_gram]
  funext x y
  simp [gram]

theorem positive_factor_iff : (M.PosSemidef ∧ M.rank ≤ r) ↔
    ∃ A : Ens H r, M = density A := by
  constructor
  · rintro ⟨h,le⟩
    obtain ⟨A,a⟩ := positive_factor h
    obtain ⟨B,b⟩ := pad A le
    exact ⟨B,a.trans b⟩
  rintro ⟨A,rfl⟩
  exact ⟨density_pos A,density_rank_le A⟩

theorem rank_iff (A : Ens H i) (r : ℕ) : RankAtMost A r ↔ (density A).rank ≤ r := by
  constructor
  · rintro ⟨_,le,B,h⟩
    rw [density_eq_iff.mpr h]
    exact (density_rank_le B).trans le
  intro le
  obtain ⟨B,h⟩ := positive_factor_iff.mp ⟨density_pos A,le⟩
  exact ⟨r,le_rfl,B,density_eq_iff.mp h⟩

theorem state_factor_iff : (State M ∧ M.rank ≤ r) ↔
    ∃ A : Ens H r, M = density A ∧ read A eye = 1 := by
  constructor
  · rintro ⟨h,le⟩
    obtain ⟨A,rfl⟩ := positive_factor_iff.mp ⟨h.1,le⟩
    exact ⟨A,rfl,(state_iff A).mp h⟩
  rintro ⟨A,rfl,h⟩
  exact ⟨(state_iff A).mpr h,density_rank_le A⟩

assert_kernel_only spectral
assert_kernel_only factor
assert_kernel_only positive_factor
assert_kernel_only positive_factor_iff
assert_kernel_only rank_iff
assert_kernel_only state_factor_iff
end
end TetraStereo.Clar.Quantum.Spectral
