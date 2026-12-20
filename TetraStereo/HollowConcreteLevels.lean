module

public import TetraStereo.HollowBrunnChord
public import TetraStereo.HollowClippedLevels

@[expose] public section

/-! Exact low-dimensional support integrals, and their application to actual
compact convex bodies in split coordinates. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Integral.Clipped
open Simplex Chord

theorem line_integral (n : ℕ) (L c : ℝ) :
    c * (∫ t in (0:ℝ)..L, (1+c-c*t)^n) =
      ((1+c)^(n+1) - (1+c-c*L)^(n+1))/((n:ℝ)+1) := by
  have h := intervalIntegral.smul_integral_comp_sub_mul (a := (0:ℝ)) (b := L)
    (fun x : ℝ => x^n) c (1+c)
  rw [smul_eq_mul,mul_zero,sub_zero,integral_pow] at h
  exact h

theorem integral_F (L c : ℝ) : (∫ t in (0:ℝ)..L, (1+c-c*t)^2) = F L c := by
  by_cases h : c = 0
  · simp [h,F]
  apply mul_left_cancel₀ h
  rw [line_integral]
  norm_num [F]
  ring

theorem integral_G (L c : ℝ) : (∫ t in (0:ℝ)..L, (1+c-c*t)^3) = G L c := by
  by_cases h : c = 0
  · simp [h,G]
  apply mul_left_cancel₀ h
  rw [line_integral]
  norm_num [G]
  ring

theorem levels_three {K : Set (Vec 2 × ℝ)} {x : Vec 2} {k s R : ℝ}
    (hK : Convex ℝ K) (hk : IsCompact K)
    (hL : x ∈ level K k) (hmax : ∀ t : ℝ, (level K t).Nonempty → t ≤ k)
    (le : k ≤ R) (sp : 3/5 < s) (base : 7/2*s^2 ≤ volume.real (Prod.fst '' K))
    (small : k ≤ 9/4 → 2*volume.real K ≤ (9/4)^3)
    (plane : 1 < k → ∀ v : ℝ, 1 < v → v ≤ 2 → v*k ≤ 3*s*(k-1) →
      2*(v-1)*volume.real (level K 1) ≤ v^2) : Levels (volume.real K) s R := by
  refine ⟨k,volume.real (level K 1),le,measureReal_nonneg,small,plane,fun hl => ?_⟩
  have ps : 0 < s := by linarith
  have pos : 0 < volume.real (Prod.fst '' K) := lt_of_lt_of_le (by positivity) base
  obtain ⟨c,lo,hi,b,v⟩ := finite_integral (by decide : 0 < 2) hK hk hl hL hmax pos
  rw [integral_F] at v
  exact ⟨c,lo,hi,base.trans b,v⟩

theorem levels_four {K : Set (Vec 3 × ℝ)} {z : Vec 3} {Y x m : ℝ}
    (hK : Convex ℝ K) (hk : IsCompact K) (mp : 0 < m)
    (vol : volume.real K = m^4*Y) (hL : z ∈ level K (m*x))
    (hmax : ∀ t : ℝ, (level K t).Nonempty → t ≤ m*x)
    (base : m^3*(43/6) ≤ volume.real (Prod.fst '' K))
    (small : ∀ a : ℝ, m*x ≤ a → 2 ≤ a → 2*volume.real K ≤ a^4)
    (down : 17/5 ≤ m*x → ∀ s, 3/5 < s → s ≤ m-1/x →
      Levels (volume.real (level K 1)) s (2*(m*x)-2)) : Levels4 Y x m := by
  rw [vol] at small
  refine ⟨volume.real (level K 1),measureReal_nonneg,small,fun h => ?_,down⟩
  have pos : 0 < volume.real (Prod.fst '' K) := lt_of_lt_of_le (by positivity) base
  obtain ⟨c,lo,hi,b,v⟩ := finite_integral (by decide : 0 < 3) hK hk (by linarith) hL hmax pos
  rw [integral_G,vol] at v
  exact ⟨c,lo,hi,base.trans b,v⟩

end Hollow.Integral.Clipped
assert_kernel_only Hollow.Integral.Clipped.line_integral
assert_kernel_only Hollow.Integral.Clipped.integral_F
assert_kernel_only Hollow.Integral.Clipped.integral_G
assert_kernel_only Hollow.Integral.Clipped.levels_three
assert_kernel_only Hollow.Integral.Clipped.levels_four
#print axioms Hollow.Integral.Clipped.levels_three
#print axioms Hollow.Integral.Clipped.levels_four
