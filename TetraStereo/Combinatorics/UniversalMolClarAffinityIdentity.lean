module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityKernel

@[expose] public section

/-! # Inner products of matching amplitudes under a complete frame -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem Frame.mean {a : Z → Bra} (h : Frame a) (u : Dir) :
    ∑ z, weight (a z) * inner (direction (a z)) u = 0 := by
  have e := h false true
  simp only [Bool.false_eq_true,ite_false] at e
  have p := congrArg Complex.re e
  have q := congrArg Complex.im e
  rw [Complex.re_sum,Complex.zero_re] at p
  rw [Complex.im_sum,Complex.zero_im] at q
  simp only [inner,mul_add,←mul_assoc,fun x => (scales x).1,
    fun x => (scales x).2.1,fun x => (scales x).2.2,sum_add_distrib,←sum_mul]
  simp only [raw,←sum_div,sum_sub_distrib,h.prob,p,q]
  ring

theorem axis_mean {a : Z → Bra} (h : Frame a) (i : Site) (u : Dir) :
    ∑ z, weight (a z) * inner (axis i (a z)) u = 0 := by
  cases e : isLeft i
  · simpa only [axis,e,Bool.false_eq_true,ite_false] using h.mean u
  simpa [axis,e,inner,mirrored,reflect] using h.mean (reflect u)

theorem total_self (f : ∀ k, Frame (F k)) (s : Bool) :
    ∑ z, conj (term F s z) * term F s z = 8 := by
  have h : (Sum.inl 0 : Site) ≠ Sum.inl 1 := by decide
  rw [←aggregate (.inl 0) (.inl 1)]
  simp only [term_self f h,joined,Bool.false_eq_true,ite_false,add_zero,mul_one,←Complex.ofReal_sum,
    ←mul_sum,(f _).mass]
  norm_num

theorem total_cross (f : ∀ k, Frame (F k)) {s t : Bool} (e : s ≠ t) :
    ∑ z, conj (term F s z) * term F t z = 2 := by
  have h : (Sum.inl 0 : Site) ≠ Sum.inl 1 := by decide
  rw [←aggregate (.inl 0) (.inl 1),sum_comm]
  have line (v : Z) : (∑ u, part (.inl 0) (.inl 1) u v (term F s) (term F t)) =
      ((2 * weight (F (.inl 1) v) : ℝ) : ℂ) := by
    let w := weight (F (.inl 1) v)
    let b := axis (.inl 1) (F (.inl 1) v)
    have a (u : Z) : part (.inl 0) (.inl 1) u v (term F s) (term F t) =
        ((2 * w * (weight (F (.inl 0) u) +
          weight (F (.inl 0) u) * inner (axis (.inl 0) (F (.inl 0) u)) b) : ℝ) : ℂ) := by
      rw [term_cross f h _ _ e]
      dsimp only [w,b]
      push_cast
      ring
    simp only [a,←Complex.ofReal_sum,←mul_sum,sum_add_distrib,(f _).mass,axis_mean (f _) _ b,
      add_zero,mul_one,w]
  simp only [line,←Complex.ofReal_sum,←mul_sum,(f _).mass]
  norm_num

assert_kernel_only total_self
assert_kernel_only total_cross

end
end TetraStereo.Clar.Affinity
