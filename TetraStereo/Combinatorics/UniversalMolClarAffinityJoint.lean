module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityShared

@[expose] public section

/-! # Joint intensity of two balanced matchings -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

/-- Along any monochromatic edge, opposite physical outcomes are required. -/
def Bright (F : Site → Bool → Bra) (C : Site → Tri) : Prop :=
  ∀ i j u v, link (F (.inr i) u) (F (.inl j) v) ≠ 0 ↔
    (C (.inr i) = C (.inl j) → u ≠ v)

theorem Bright.accepts (h : Bright F C) (s : Bool) (z : Site → Bool) :
    term F s z ≠ 0 ↔ ∀ i, atBit (mask C s) i = true → z (.inr i) ≠ z (.inl (step s i)) := by
  have u : atBit (mask C s) = matchBit C s := seeds.apply_symm_apply _
  simp only [term_links,prod_ne_zero_iff,h _ _ _ _,u,matchBit,decide_eq_true_eq,mem_univ,
    forall_const]

def shared (F : Site → Bool → Bra) (z : Site → Bool) :=
  ‖term F false z‖ * ‖term F true z‖

def joint (h : ℕ) : ℝ := commonSize h * ((2:ℝ)^h/8)

theorem joint_count (p : Palette F C) (e : hits C false = hits C true) (w : Bright F C) :
    (∑ z, shared F z) = joint (hits C false) := by
  let S := common (mask C false) (mask C true)
  have t (z) : S z ↔ term F false z ≠ 0 ∧ term F true z ≠ 0 :=
    ((w.accepts false z).and (w.accepts true z)).symm
  have f (z) : shared F z = if S z then level C false else 0 := by
    rw [shared]
    by_cases a : S z
    · rw [ite_eq_left a]
      obtain ⟨x,y⟩ := (t z).mp a
      have i := level_nonzero p false z x
      have j := level_nonzero p true z y
      have v : level C false = level C true := by rw [level,level,e]
      rw [Complex.normSq_eq_norm_sq] at i j
      rw [←v] at j
      have u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (i.trans j.symm)
      rw [u,←sq,j]
    rw [ite_eq_right a]
    simp only [t,not_and_or,not_not] at a
    rcases a with a|a <;> simp [a]
  simp only [f]
  rw [←sum_filter,sum_const,nsmul_eq_mul,shared_size (by rw [mask_weight,mask_weight,e]),
    mask_weight]
  rfl

theorem real_joint (p : Palette F C) (e : hits C false = hits C true) (w : Bright F C) :
    Real.sqrt 240 * (∑ z, |(cross F z).re|) = 16 - 2 * joint (hits C false) := by
  have f (z) : Real.sqrt 240 * |(cross F z).re| =
      Complex.normSq (term F false z) + Complex.normSq (term F true z) - 2 * shared F z := by
    rw [←abs_of_nonneg (Real.sqrt_nonneg 240),←abs_mul,(parts z).1,shared]
    by_cases a : term F false z = 0
    · simp [a,abs_of_nonneg (Complex.normSq_nonneg _)]
    by_cases b : term F true z = 0
    · simp [b,abs_of_nonneg (Complex.normSq_nonneg _)]
    have h : Complex.normSq (term F false z) = Complex.normSq (term F true z) := by
      rw [level_nonzero p _ z a,level_nonzero p _ z b,level,level,e]
    rw [h,sub_self,abs_zero,Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h]
    ring
  rw [mul_sum]
  simp only [f,sum_sub_distrib,sum_add_distrib,←mul_sum,term_total p.frame,joint_count p e w]
  norm_num

assert_kernel_only real_joint

end
end TetraStereo.Clar.Affinity
