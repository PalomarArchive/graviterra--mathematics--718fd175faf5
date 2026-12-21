module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchSingleton

@[expose] public section

/-! # Coordinates in a forced plane and two-dimensional elimination -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def nontrivial (x y : ℝ) := x ≠ 0 ∨ y ≠ 0

def pin (a b c x y : ℝ) : Dir := ⟨-b*x-c*y,a*x,a*y⟩

theorem pinned {a b c : ℝ} {t : Dir} (ha : a ≠ 0) (h : inner t t = 1)
    (e : a*t.x+b*t.y+c*t.z=0) : ∃ x y, nontrivial x y ∧ t = pin a b c x y := by
  refine ⟨t.y/a,t.z/a,?_,?_⟩
  · by_contra k
    unfold nontrivial at k
    push Not at k
    have b₀ := (div_eq_zero_iff.mp k.1).resolve_right ha
    have c₀ := (div_eq_zero_iff.mp k.2).resolve_right ha
    rw [b₀,c₀,mul_zero,mul_zero,add_zero,add_zero] at e
    have a₀ := (mul_eq_zero.mp e).resolve_left ha
    simp [inner,a₀,b₀,c₀] at h
  have r : t.x = -b*(t.y/a)-c*(t.z/a) := by
    field_simp
    linarith only [e]
  cases t
  simp only [pin,mul_div_cancel₀ _ ha]
  congr 1

theorem perpendicular {a b z w : ℝ} (t : nontrivial z w)
    (e : a*z+b*w=0) : ∃ s, s*z = -b ∧ s*w = a := by
  rcases t with u|u
  · refine ⟨-b/z,div_mul_cancel₀ _ u,?_⟩
    field_simp
    linarith only [e]
  refine ⟨a/w,?_,div_mul_cancel₀ _ u⟩
  field_simp
  linarith only [e]

theorem nonzero_squares {x y : ℝ} (e : nontrivial x y) : 0 < x^2+y^2 := by
  rcases e with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

assert_kernel_only pinned
assert_kernel_only perpendicular

end
end TetraStereo.Clar.Affinity.Batch
