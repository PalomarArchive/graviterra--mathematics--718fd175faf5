module

public import TetraStereo.HollowSimplexMean

@[expose] public section

/-! In base dimension at least two the Sylvester weights away from the
distinguished apex are at least two. Comparing the integral of an affine
height with its value at the mark forces all other vertex heights to vanish. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k : ℕ} {Q : Set (Space k)} {y : Space k} {v : Fin k → Space k}

theorem rigid_weights_two (kp : 2 ≤ k) (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (rigid : ∀ i, a (σ i) * (f 1 i.val + 1) = f 1 k) (j : Fin k) : 2 ≤ a j := by
  obtain ⟨i,rfl⟩ := σ.surjective j
  have mono : Monotone (f 1) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [f.eq_2]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h : 2 ≤ f 1 (k-1) := mono (show 1 ≤ k-1 by omega)
  have d : f 1 i.val + 1 < f 1 k := by
    have le := mono (show i.val ≤ k-1 by omega)
    have e : f 1 k = f 1 (k-1)*(f 1 (k-1)+1) :=
      (congrArg (f 1) (show k = k-1+1 by omega)).trans (f.eq_2 _ _)
    rw [e]
    exact (Nat.add_le_add_right le 1).trans_lt
      (lt_mul_of_one_lt_left (Nat.succ_pos _) h)
  by_contra! lt
  exact d.not_ge ((rigid i).symm.trans_le (mul_le_of_le_one_left (Nat.zero_le _) (by omega)))

theorem weighted_vertex_sum (a : Fin k → ℕ) (rel : y + ∑ i, (a i:ℝ) • v i = 0)
    (tot : 1 + ∑ i, a i = f 1 k) (h : Space k →ᵃ[ℝ] ℝ) (h0 : h 0 = 1) :
    h y + ∑ i, (a i:ℝ) * h (v i) = (f 1 k:ℝ) := by
  have l (x : Space k) : h.linear x = h x - 1 := by
    simpa [h0] using h.linear_apply_vsub x 0
  have e := congrArg h.linear rel
  rw [map_add,map_sum,map_zero] at e
  simp only [map_smul,smul_eq_mul] at e
  simp only [l,mul_sub,mul_one,Finset.sum_sub_distrib] at e
  have w : 1 + ∑ i, (a i:ℝ) = (f 1 k:ℝ) := by exact_mod_cast tot
  linarith only [e,w]

theorem vertex_sum_lower (hi : (0:Space k) ∈ interior Q)
    (shape : Q = convexHull ℝ (insert y (range v)))
    (eq : (k.factorial:ℝ)*volume.real Q = f 1 k)
    (h : Space k →ᵃ[ℝ] ℝ)
    (high : (f 1 k:ℝ)^2 ≤ ((k+1).factorial:ℝ)*(∫ x in Q, h x)) :
    (f 1 k:ℝ) ≤ h y + ∑ i, h (v i) := by
  have cp : IsCompact Q := shape.symm ▸ ((finite_range v).insert y).isCompact_convexHull ℝ
  have fp : (0:ℝ) < f 1 k := eq ▸ mul_pos (by positivity) (volume_positive cp ⟨0,hi⟩)
  have s := simplex_mean y v h
  rw [←shape] at s
  apply (mul_le_mul_iff_right₀ fp).mp
  rw [←pow_two]
  refine high.trans_eq ?_
  rw [s,←eq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem peak_height (kp : 2 ≤ k) (hi : (0:Space k) ∈ interior Q)
    (shape : Q = convexHull ℝ (insert y (range v)))
    (eq : (k.factorial:ℝ)*volume.real Q = f 1 k)
    (a : Fin k → ℕ) (rel : y + ∑ i, (a i:ℝ) • v i = 0)
    (tot : 1 + ∑ i, a i = f 1 k)
    (σ : Equiv.Perm (Fin k)) (rigid : ∀ i, a (σ i) * (f 1 i.val + 1) = f 1 k)
    (h : Space k →ᵃ[ℝ] ℝ) (h0 : h 0 = 1) (nn : ∀ x ∈ Q, 0 ≤ h x)
    (high : (f 1 k:ℝ)^2 ≤ ((k+1).factorial:ℝ)*(∫ x in Q, h x)) :
    h y = f 1 k := by
  have lower := vertex_sum_lower hi shape eq h high
  have weighted := weighted_vertex_sum a rel tot h h0
  have nz (i) : 0 ≤ h (v i) := nn _ (by
    rw [shape]
    exact subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self i)))
  have cmp : 2 * (∑ i, h (v i)) ≤ ∑ i, (a i:ℝ) * h (v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast rigid_weights_two kp a σ rigid i) (nz i)
  have nonneg : 0 ≤ ∑ i, h (v i) := Finset.sum_nonneg fun i _ => nz i
  linarith only [lower,weighted,cmp,nonneg]

end Hollow.Marked
assert_kernel_only Hollow.Marked.rigid_weights_two
assert_kernel_only Hollow.Marked.weighted_vertex_sum
assert_kernel_only Hollow.Marked.vertex_sum_lower
assert_kernel_only Hollow.Marked.peak_height
#print axioms Hollow.Marked.peak_height
