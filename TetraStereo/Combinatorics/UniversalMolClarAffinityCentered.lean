module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityInvolution

@[expose] public section

/-! # Three distinct centered insertions have zero expectation -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

theorem centered_three (f : ∀ i, Frame (F i)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {a d r : Z → ℝ} (u : Centered (F i) a) (v : Centered (F j) d)
    (w : Centered (F k) r) (b : Bool) :
    ∑ z, law F b z * (a (z i) * d (z j) * r (z k)) = 0 := by
  let g (l : Site) (x : Z) := (if l = i then a x else 1) *
    (if l = j then d x else 1) * (if l = k then r x else 1)
  let q (l : Site) : ℂ := (if l = i then -1 else 1) *
    (if l = j then -1 else 1) * (if l = k then -1 else 1)
  have h : OddTest F g := by
    refine ⟨q,by simp only [q,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true];norm_num,?_⟩
    intro l s t
    by_cases x : l = i
    · subst l
      simpa [q,g,ij,ik] using u.reverse s t
    by_cases y : l = j
    · subst l
      simpa [q,g,x,jk] using v.reverse s t
    by_cases z : l = k
    · subst l
      simpa [q,g,x,y] using w.reverse s t
    simpa [q,g,x,y,z] using (f l).reverse s t
  simpa only [g,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] using h.zero b

def indicator (f : Z → Bra) (u v : Z) := (if v = u then 1 else 0) - weight (f u)

theorem Frame.center_indicator {f : Z → Bra} (h : Frame f) (u : Z) :
    Centered f (indicator f u) := by
  simp [Centered,indicator,mul_sub,sum_sub_distrib,←sum_mul,h.mass]

theorem Frame.center_direction {f : Z → Bra} (h : Frame f) (v : Dir) :
    Centered f (fun u => inner v (direction (f u))) := by
  have a := h false true
  have x := congrArg Complex.re a
  have y := congrArg Complex.im a
  simp only [Complex.re_sum,Complex.im_sum,Bool.false_eq_true,ite_false,
    Complex.zero_re,Complex.zero_im] at x y
  have t (u) : weight (f u) * inner v (direction (f u)) =
      v.x * (raw (f u)).x + v.y * (raw (f u)).y + v.z * (raw (f u)).z := by
    simp only [inner,←(scales (f u)).1,←(scales (f u)).2.1,←(scales (f u)).2.2]
    ring
  simp only [Centered,t,raw,sum_add_distrib,←mul_sum,←sum_div,sum_sub_distrib,h.prob,x,y]
  ring

theorem Frame.center_axis {f : Z → Bra} (h : Frame f) (j : Site) (v : Dir) :
    Centered f (fun u => inner v (axis j (f u))) := by
  cases e : isLeft j
  · simpa only [axis,e,Bool.false_eq_true,ite_false] using h.center_direction v
  simpa [axis,e,inner,mirrored,reflect] using h.center_direction (reflect v)

assert_kernel_only centered_three
assert_kernel_only Frame.center_axis

end
end TetraStereo.Clar.Affinity
